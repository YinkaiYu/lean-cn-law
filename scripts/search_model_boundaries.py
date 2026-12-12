"""Search fixed, mapped cases only. Replay concrete results with the library kernel."""
import argparse
import json
import subprocess
import sys

import z3

from search_boundaries import POLICY_URL, ROOT, bonus_net, solve

IMPORTS = """import CnLaw.Semantics.Economic.Taxation.IncomeTax
import CnLaw.Semantics.Social.SocialInsurance.FundFraud
import CnLaw.Semantics.Social.LaborContract.DispatchRatio
import CnLaw.Semantics.Administrative.AdministrativePenalty.Limitation
open CnLaw.Semantics
"""

BONUS = dict(model="IncomeTax", source="财政部 税务总局公告2023年第30号 第一条及附表",
             url=POLICY_URL, unit="fen")
FINE = dict(model="SocialInsuranceFundFraud", source="社会保险经办条例 第55条 (2023)",
            unit="fen", inclusive_multipliers=["2/1", "5/1"])
RATIO = dict(model="LaborDispatchRatio", source="劳务派遣暂行规定 第4、25、27条 (2014)",
             unit="person", cap="1/10")
TIME = dict(model="AdministrativePenaltyLimitation", source="行政处罚法 第36条 (2021)",
            unit="ordinal day", approximation="365 days/year, start excluded, last day included")


def search(metadata, condition, target, domain, predicate, sample):
    """Enumerate centers with both neighbours in the closed domain."""
    row = dict(metadata, condition=condition, target=target, domain=domain)
    x = z3.Int("center")
    query = z3.Solver()
    lo, hi = domain
    query.add(lo < x, x < hi, predicate(x))
    centers = []
    try:
        while (model := solve(query)) is not None:
            center = model[x].as_long()
            centers.append(center)
            query.add(x != center)
    except RuntimeError as exc:
        return dict(row, status="unknown", reason=str(exc))
    if not centers:
        return dict(row, status="unsat")
    return dict(row, status="sat", boundaries=[
        dict(center=n, points=[sample(i) for i in (n - 1, n, n + 1)])
        for n in sorted(centers)
    ])


def bonus(gross):
    net = z3.simplify(bonus_net(z3.IntVal(gross))).as_long()
    return dict(grossFen=gross, netFen=net,
                claim=f"IncomeTax.bonusSeparateNetFen {gross} = {net}")


def fine(amount):
    def inside(n):
        return z3.And(2 * amount <= n, n <= 5 * amount)

    def point(n):
        ok = z3.is_true(z3.simplify(inside(n)))
        return dict(fineFen=n, inBand=ok, claim=(
            f"(SocialInsuranceFundFraud.assess true {amount} .nonProvider).map "
            f"(fun o => o.inFineBand {n}) = some {str(ok).lower()}"))

    return search(FINE, dict(established=True, amountFen=amount, actor="nonProvider"),
                  "inclusive fine endpoints", [0, 6 * amount],
                  lambda n: z3.And(inside(n), z3.Or(z3.Not(inside(n - 1)),
                                                    z3.Not(inside(n + 1)))), point)


def dispatch():
    # Vary declared headcount only. One confirmed dispatch, seven genuine contractors.
    def within(n):
        return 10 * (n + 1) <= 18 + n + 1

    def point(n):
        result = "withinCap" if within(n) else "aboveCap"
        return dict(declared=n, ratio=f"{n+1}/{19+n}", result=result, claim=(
            f"LaborDispatchRatio.assess .ordinary (some ⟨18, {n}, 1, 7⟩) = "
            f".{result} ⟨{n+1}, {19+n}, by decide⟩"))

    return search(RATIO, dict(scope="ordinary", direct=18, confirmedAsDispatch=1,
                              genuineOutsourcing=7),
                  "last declared count within cap", [0, 20],
                  lambda n: z3.And(within(n), z3.Not(within(n + 1))), point)


def limitation(safety, harm, end=None):
    years = 5 if safety and harm else 2
    start = 10 if end is None else end
    last = start + years * 365
    suffix = "" if end is None else "Continuous"
    args = f"false {str(safety).lower()} {str(harm).lower()} 10"
    if end is not None:
        args += f" {end}"

    def point(day):
        return dict(discoveryDay=day, inTime=day <= last, claim=(
            f"AdministrativePenaltyLimitation.limitationVerdict{suffix} "
            f"{args} {day} = some {str(day <= last).lower()}"))

    return search(dict(TIME, statutoryYears=years),
                  dict(otherLawProvides=False, lifeHealthOrFinancialSafety=safety,
                       harmfulConsequence=harm, occurrenceDay=10, endDay=end),
                  "last in-time discovery day", [11, 2000],
                  lambda d: z3.And(d <= last, d + 1 > last), point)


def cases():
    for domain in ([0, 100_000_000], [0, 3_600_000]):
        yield search(BONUS, "eligible resident, separate taxation through 2027",
                     "adjacent net drop after center", domain,
                     lambda n: bonus_net(n + 1) < bonus_net(n), bonus)
    yield dict(BONUS, condition="combined taxation", status="inapplicable")
    yield fine(101)
    for established, amount in (("false", 101), ("true", 0)):
        yield dict(FINE, condition=f"established={established}, amountFen={amount}, nonProvider",
                   status="inapplicable", claim=(
                       f"SocialInsuranceFundFraud.assess {established} {amount} .nonProvider = none"))
    yield dict(FINE, condition="actor unclassified", status="unknown")
    yield dispatch()
    basis = "foreignEnterpriseResidentRepresentativeOffice"
    for condition, args, expected, status in (
        ("Art.25 exemption", f"(.exempt .{basis}) none", f".exempt .{basis}", "inapplicable"),
        ("zero workforce", ".ordinary (some ⟨0, 0, 0, 7⟩)", ".noWorkforce", "inapplicable"),
        ("missing counts", ".ordinary none", ".requiresReview", "unknown"),
        ("unresolved scope", ".requiresReview none", ".requiresReview", "unknown"),
    ):
        yield dict(RATIO, condition=condition, status=status,
                   claim=f"LaborDispatchRatio.assess {args} = {expected}")
    for safety in (False, True):
        for harm in (False, True):
            yield limitation(safety, harm)
    yield limitation(False, False, end=100)
    for condition, args in (("other law applies", "true false false 10 11"),
                            ("same day", "false false false 10 10")):
        yield dict(TIME, condition=condition, status="inapplicable",
                   claim=f"AdministrativePenaltyLimitation.limitationVerdict {args} = none")


def claims(row):
    if "claim" in row:
        yield row["claim"]
    for boundary in row.get("boundaries", []):
        if row["model"] == "IncomeTax":
            n = boundary["center"]
            yield f"IncomeTax.bonusSeparateNetFen {n+1} < IncomeTax.bonusSeparateNetFen {n}"
        for point in boundary["points"]:
            yield point["claim"]


def replay(rows):
    checks = []
    for row in rows:
        statements = list(claims(row))
        row["lean"] = "pending" if statements else "not_run"
        checks.extend(f"example : {s} := by decide" for s in statements)
    if not checks:
        return True
    try:
        subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, check=True,
                       input=IMPORTS + "\n".join(checks) + "\n", encoding="utf-8",
                       stdout=sys.stderr)
    except (OSError, subprocess.CalledProcessError) as exc:
        print(exc, file=sys.stderr)
        return False
    for row in rows:
        if row["lean"] == "pending":
            row["lean"] = "verified"
    return True


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    batch = list(cases())
    ok = replay(batch)
    print(json.dumps(batch, ensure_ascii=False, sort_keys=True, indent=2))
    sys.exit(0 if ok else 1)
