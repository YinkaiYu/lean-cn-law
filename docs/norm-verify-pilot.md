# Norm–Semantics advisory verification

See [Discussion #1023](https://github.com/lean-cn-law/lean-cn-law/discussions/1023#discussioncomment-20342865)
and [#1641](https://github.com/lean-cn-law/lean-cn-law/issues/1641).

```sh
lake build CnLawNormVerify
python3 -B scripts/norm_verify_advisory.py
```

This is an opt-in pilot, not a required CI check. Neither Semantics nor
CnLawNational imports this target. It demonstrates explicit edition and
paragraph bindings for the current fixtures, not automatic historical version
identification. Lookup returns candidates, not an assertion of equivalence.

- **Kernel:** retain existing applicability, exception, conflict and
  three-valued factual semantics. The legal calendar is not implemented here.
- **Semantics.Shared:** expose typed bound/basis or residual information.
  The basis is supplied by a reviewed adapter. Unknown membership stays unknown.
- **NormVerify:** join the two layers by position, report unmatched or
  incomparable cases, and check witnesses on agreed bases.
- **Python:** the M3.4 scanner and this pilot share exact numeral conversion and
  boundary vocabulary. The Python bridge only proposes evidence on explicit
  source spans; Lean checks the typed comparison, not the parsing semantics.

The fixtures cover Civil Code 192 (two prohibitions at one position), Civil Code
194 (calendar months versus an explicit 180-day approximation; a separately
reviewable residual), Constitution 34 (source candidate without a manually
paired theorem), and a synthetic day-10 strict/inclusive counterexample.
No global pairing table, model call, required status check, or legal defect
finding is introduced.

## Cross-provision regression

`CnLawNormVerify.CrossProvision` links Civil Code 188(1), 188(2), and 195(1)
to the existing `CivilTimeLimits.timely_demand_restarts` theorem. The
reviewed scope covers the ordinary three-year period and its knowledge-date
origin, the twenty-year ceiling, and interruption by a timely holder demand.
It separately records that special periods, court-granted extensions, and other
grounds for interruption are not proved by this theorem. The fixture checks
candidate retrieval and a concrete capped restart with a synthetic calendar;
it does not rank the extracted rules or claim to cover either article in full.
