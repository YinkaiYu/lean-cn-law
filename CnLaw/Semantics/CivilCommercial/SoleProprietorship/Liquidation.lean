/-!
# 个人独资企业解散时的债权申报与清偿

《中华人民共和国个人独资企业法》（2000-01-01 施行）第 27、29、31 条，
对应全国层 CivilCommercial.S014 的 i_35、i_36、i_38、i_40。
另核法释〔2012〕16 号批复（2012-12-18 施行）的程序入口与终结后未受偿额。

以依法解散、适用本法的个人独资企业为限。程序类型和送达事实由外部查明。
申报时间与债权是否存续分别处理，不能从申报期经过直接推出实体权利消灭。
-/
namespace CnLaw.Semantics.SoleProprietorshipLiquidation

/-- 指定清算人为债权人申请、法院指定。实际参照破产清算时另列。 -/
inductive Route where
  | investor
  | appointed
  | bankruptcy
  deriving DecidableEq, Repr

/-- 已核实收到书面通知，或确认未收到通知但有有效公告，或尚未核实起算依据。 -/
inductive Service where
  | received
  | publicationOnly
  | unverified
  deriving DecidableEq, Repr

inductive Filing where
  | notPastInvestorLimit
  | pastInvestorLimit
  | checkService
  | checkCourtDirections
  | useBankruptcyRules
  deriving DecidableEq, Repr

/-- 第 27 条第 2 款。日序从已核实的起算事件计，事件当天为 0。
    只核超过通常申报日数与否，不判断当日申报效力，不换算日历、节假日或展期。 -/
def filing (route : Route) (service : Service) (day : Nat) : Filing :=
  match route, service with
  | .bankruptcy, _ => .useBankruptcyRules
  | .appointed, _ => .checkCourtDirections
  | .investor, .unverified => .checkService
  | .investor, .received =>
      if day ≤ 30 then .notPastInvestorLimit else .pastInvestorLimit
  | .investor, .publicationOnly =>
      if day ≤ 60 then .notPastInvestorLimit else .pastInvestorLimit

theorem not_past_iff (route : Route) (s : Service) (d : Nat) :
    filing route s d = .notPastInvestorLimit ↔ route = .investor ∧
      ((s = .received ∧ d ≤ 30) ∨ (s = .publicationOnly ∧ d ≤ 60)) := by
  cases route <;> cases s <;> simp [filing]

theorem after_iff (route : Route) (s : Service) (d : Nat) :
    filing route s d = .pastInvestorLimit ↔ route = .investor ∧
      ((s = .received ∧ 30 < d) ∨ (s = .publicationOnly ∧ 60 < d)) := by
  cases route <;> cases s <;> simp [filing]

/-- 同一日序下两种起算依据产生不同窗口判断的精确区间。 -/
theorem windows_differ_iff (d : Nat) :
    filing .investor .received d ≠ filing .investor .publicationOnly d ↔
      30 < d ∧ d ≤ 60 := by
  simp only [filing]
  split <;> split <;> simp <;> omega

theorem no_inferred_recipient (s : Service) (d : Nat) :
    filing .appointed s d = .checkCourtDirections ∧
    filing .bankruptcy s d = .useBankruptcyRules ∧
    filing .investor .unverified d = .checkService := by
  exact ⟨rfl, rfl, rfl⟩

/-- 批复第一段。第一项是不能清偿到期债务，逾期本身不足以确定这一事实。
    满足条件只说明可以参照，不代替法院作程序选择。 -/
def mayRefer (unableToPayDue insufficientAssets manifestInability : Bool) : Bool :=
  unableToPayDue && (insufficientAssets || manifestInability)

theorem referral_iff (due insufficient manifest : Bool) :
    mayRefer due insufficient manifest = true ↔
      due = true ∧ (insufficient = true ∨ manifest = true) := by
  simp [mayRefer]

/-- 普通解散清算中核定的第 29 条各组债务总额，单位为分。
    第一组包含所欠职工工资和社会保险费用，不为同组内部另设顺位。 -/
structure Debts where
  labor : Nat
  tax : Nat
  other : Nat
  deriving DecidableEq, Repr

def Debts.total (d : Debts) : Nat := d.labor + d.tax + d.other

structure Plan where
  paid : Debts
  surplus : Nat
  shortfall : Nat
  deriving DecidableEq, Repr

/-- 仅以可按第 29 条分配的企业净财产为限。第 31 条对应尚待投资人清偿的缺口，
    不预设实际能够追回的金额。 -/
private def ordinary (d : Debts) (assets : Nat) : Plan :=
  let first := min assets d.labor
  let second := min (assets - first) d.tax
  let third := min (assets - first - second) d.other
  ⟨⟨first, second, third⟩, assets - d.total, d.total - assets⟩

/-- 清算人由法院指定不当然等于参照破产程序。后者不套用本模型的普通三顺位。 -/
def allocate (route : Route) (d : Debts) (assets : Nat) : Option Plan :=
  if route = .bankruptcy then none else some (ordinary d assets)

theorem allocate_none_iff (route : Route) (d : Debts) (a : Nat) :
    allocate route d a = none ↔ route = .bankruptcy := by
  simp [allocate]

theorem ordinary_routes_agree (d : Debts) (a : Nat) :
    allocate .appointed d a = allocate .investor d a := rfl

private theorem ordinary_of_some {route : Route} {d : Debts} {a : Nat} {p : Plan}
    (h : allocate route d a = some p) : p = ordinary d a := by
  unfold allocate at h
  split at h
  · contradiction
  · exact (Option.some.inj h).symm

/-- 逐顺位前缀合计均等于可分财产与该前缀债务的较小者。 -/
theorem priority_totals (route : Route) (d : Debts) (a : Nat) (p : Plan)
    (h : allocate route d a = some p) :
    p.paid.labor = min a d.labor ∧
    p.paid.labor + p.paid.tax = min a (d.labor + d.tax) ∧
    p.paid.total = min a d.total := by
  rw [ordinary_of_some h]
  simp [ordinary, Debts.total]
  have addTier (a b c : Nat) :
      min a b + min (a - min a b) c = min a (b + c) := by omega
  rw [Nat.sub_sub, addTier, addTier]
  exact ⟨rfl, rfl⟩

theorem no_overpayment (route : Route) (d : Debts) (a : Nat) (p : Plan)
    (h : allocate route d a = some p) :
    p.paid.labor ≤ d.labor ∧ p.paid.tax ≤ d.tax ∧ p.paid.other ≤ d.other := by
  rw [ordinary_of_some h]
  exact ⟨Nat.min_le_right _ _, Nat.min_le_right _ _, Nat.min_le_right _ _⟩

theorem lower_tier_iff (route : Route) (d : Debts) (a : Nat) (p : Plan)
    (h : allocate route d a = some p) :
    (0 < p.paid.tax ↔ 0 < d.tax ∧ d.labor < a) ∧
    (0 < p.paid.other ↔ 0 < d.other ∧ d.labor + d.tax < a) := by
  obtain ⟨h₁, h₂, h₃⟩ := priority_totals _ _ _ _ h
  unfold Debts.total at h₃
  omega

theorem conservation (route : Route) (d : Debts) (a : Nat) (p : Plan)
    (h : allocate route d a = some p) :
    p.paid.total + p.surplus = a ∧ p.paid.total + p.shortfall = d.total ∧
    (0 < p.shortfall ↔ a < d.total) ∧ (0 < p.surplus ↔ d.total < a) := by
  obtain ⟨_, _, ht⟩ := priority_totals _ _ _ _ h
  rw [ht, ordinary_of_some h]
  simp only [ordinary]
  omega

private theorem add_tranches (a b d x y z : Nat) (hx : x = min a d)
    (hy : y = min b (d - x)) (hz : z = min (a + b) d) : x + y = z := by
  omega

/-- 两份可分财产依次加入时，先清偿再用追加财产清偿余额，等于一次合并清偿。 -/
theorem successive_payments (route : Route) (d : Debts) (a b : Nat) (x y z : Plan)
    (hx : allocate route d a = some x)
    (hy : allocate route
      ⟨d.labor - x.paid.labor, d.tax - x.paid.tax, d.other - x.paid.other⟩ b = some y)
    (hz : allocate route d (a + b) = some z) :
    x.paid.labor + y.paid.labor = z.paid.labor ∧
    x.paid.tax + y.paid.tax = z.paid.tax ∧
    x.paid.other + y.paid.other = z.paid.other ∧
    x.surplus + y.surplus = z.surplus ∧ y.shortfall = z.shortfall := by
  obtain ⟨x₁, x₂, x₃⟩ := priority_totals _ _ _ _ hx
  obtain ⟨y₁, y₂, y₃⟩ := priority_totals _ _ _ _ hy
  obtain ⟨z₁, z₂, z₃⟩ := priority_totals _ _ _ _ hz
  have hbounds := no_overpayment _ _ _ _ hx
  have residual {u v w k : Nat} (hu : w ≤ u) (hv : k ≤ v) :
      (u - w) + (v - k) = (u + v) - (w + k) := by omega
  have l := add_tranches _ _ _ _ _ _ x₁ y₁ z₁
  have lt : x.paid.labor + x.paid.tax + (y.paid.labor + y.paid.tax) =
      z.paid.labor + z.paid.tax := by
    apply add_tranches _ _ _ _ _ _ x₂ _ z₂
    rw [y₂]
    exact congrArg (min b) (residual hbounds.1 hbounds.2.1)
  have all : x.paid.total + y.paid.total = z.paid.total := by
    apply add_tranches _ _ _ _ _ _ x₃ _ z₃
    rw [y₃]
    simp only [Debts.total]
    rw [residual hbounds.1 hbounds.2.1,
        residual (Nat.add_le_add hbounds.1 hbounds.2.1) hbounds.2.2]
  clear x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃
  obtain ⟨xa, _, _⟩ := conservation _ _ _ _ hx
  obtain ⟨yb, yd, _⟩ := conservation _ _ _ _ hy
  obtain ⟨zc, zd, _⟩ := conservation _ _ _ _ hz
  simp only [Debts.total] at *
  omega

/-- 批复第二段。参照破产清算且法院已裁定终结，核对单笔仍可主张的未受偿额。
    债权须另经核定且仍存续。超收或终结未经确认，均不据本段推算。 -/
def afterClosure (route : Route) (closed : Bool) (claim paid : Nat) : Option Nat :=
  if route = .bankruptcy ∧ closed = true ∧ paid ≤ claim then some (claim - paid) else none

theorem closure_none_iff (route : Route) (closed : Bool) (c p : Nat) :
    afterClosure route closed c p = none ↔ route ≠ .bankruptcy ∨ closed = false ∨ c < p := by
  cases route <;> cases closed <;> simp [afterClosure]

theorem closure_amount_iff (route : Route) (closed : Bool) (c p r : Nat) :
    afterClosure route closed c p = some r ↔
      route = .bankruptcy ∧ closed = true ∧ p + r = c := by
  cases route <;> cases closed <;> simp [afterClosure] <;> omega

example : filing .investor .received 30 = .notPastInvestorLimit := by decide
example : filing .investor .received 31 = .pastInvestorLimit := by decide
example : filing .investor .publicationOnly 60 = .notPastInvestorLimit := by decide
example : filing .investor .publicationOnly 61 = .pastInvestorLimit := by decide
example : filing .investor .unverified 0 = .checkService := by decide
example : filing .appointed .received 31 = .checkCourtDirections := by decide
example : mayRefer false true true = false := by decide
example : mayRefer true false true = true := by decide

example : allocate .investor ⟨50, 20, 30⟩ 0 = some ⟨⟨0, 0, 0⟩, 0, 100⟩ := by decide
example : allocate .investor ⟨50, 20, 30⟩ 50 = some ⟨⟨50, 0, 0⟩, 0, 50⟩ := by decide
example : allocate .appointed ⟨50, 20, 30⟩ 71 = some ⟨⟨50, 20, 1⟩, 0, 29⟩ := by decide
example : allocate .investor ⟨50, 20, 30⟩ 100 = some ⟨⟨50, 20, 30⟩, 0, 0⟩ := by decide
example : allocate .investor ⟨50, 20, 30⟩ 101 = some ⟨⟨50, 20, 30⟩, 1, 0⟩ := by decide
example : allocate .bankruptcy ⟨50, 20, 30⟩ 71 = none := by decide
example : afterClosure .appointed true 100 71 = none := by decide
example : afterClosure .bankruptcy false 100 71 = none := by decide
example : afterClosure .bankruptcy true 100 101 = none := by decide
example : afterClosure .bankruptcy true 100 100 = some 0 := by decide
example : afterClosure .bankruptcy true 100 71 = some 29 := by decide

end CnLaw.Semantics.SoleProprietorshipLiquidation
