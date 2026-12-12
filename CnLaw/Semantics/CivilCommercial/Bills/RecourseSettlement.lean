import CnLawNational.S.CivilCommercial.S009

/-!
# 纸质汇票追索中的拒绝证明、相对人与清偿

《票据法》（2004 年修正）第二章第七节，结合最高法票据纠纷规定（2020 年修正）。
限无期后背书、身份和签章先后已查明的列举组合。另对回头背书核验第 69 条。
各函数分别检验一个环节，未排除某一事由不等于判给票款。
-/

namespace CnLaw.Semantics.BillSettlement
open CnLawNational.S.CivilCommercial.S009

theorem source_locations :
    [Loc.mk s_61 "1" (some 0), ⟨s_61, "2", some 1⟩, ⟨s_62, "1", some 0⟩,
     ⟨s_63, "1", some 0⟩, ⟨s_64, "1", some 0⟩, ⟨s_64, "2", some 1⟩,
     ⟨s_65, "1", some 0⟩, ⟨s_68, "1", some 0⟩, ⟨s_68, "2", some 1⟩,
     ⟨s_68, "3", some 2⟩, ⟨s_69, "1", some 0⟩,
     ⟨s_70, "1", some 0⟩, ⟨s_71, "1", some 0⟩].all Loc.inForce = true ∧
    s_61.childPaths = [[2,1], [2,2], [2,3]] ∧
    s_70.childPaths = [[1,1], [1,2], [1,3]] ∧ s_71.childPaths = s_70.childPaths := by
  decide

/-- 第 61 条。到期后须已请求付款被拒。到期前各事由的主体、时间与法律性质均已核定。 -/
inductive Event where
  | refusedPaymentAtMaturity
  | refusedAcceptanceBefore
  | deathOrFlightBefore
  | declaredBankruptBefore
  | orderedToCeaseForViolationBefore
  | noGround
  | unknown
  deriving DecidableEq, Repr

/-- 第 62–65 条。缺失限已查明不能出示或未在规定期限提供，不能以资料不全代替。 -/
inductive Evidence where
  | adequate
  | failed
  | unverified
  deriving DecidableEq, Repr

/-- 证明类型已经核定。其他合法证明包括依法认可且及时提供的第 63 条替代证明。
    第 64 条两种法定等效文书必须和事由相符。文书错配时仍需查有无其他合格证明。 -/
inductive Record where
  | refusalCertificateOrReturnSlip
  | timelyLawfulAlternative
  | bankruptcyOrder
  | cessationPenalty
  | failureEstablished
  | pending
  deriving DecidableEq, Repr

def evidence (e : Event) : Record → Evidence
  | .refusalCertificateOrReturnSlip | .timelyLawfulAlternative => .adequate
  | .bankruptcyOrder =>
    if e = .declaredBankruptBefore then .adequate else .unverified
  | .cessationPenalty =>
    if e = .orderedToCeaseForViolationBefore then .adequate else .unverified
  | .failureEstablished => .failed
  | .pending => .unverified

theorem evidence_failed_iff (e : Event) (r : Record) :
    evidence e r = .failed ↔ r = .failureEstablished := by
  cases r <;> simp [evidence] <;> grind

theorem matching_substitute (e : Event) :
    (evidence e .bankruptcyOrder = .adequate ↔ e = .declaredBankruptBefore) ∧
    (evidence e .cessationPenalty = .adequate ↔ e = .orderedToCeaseForViolationBefore) := by
  simp [evidence]

/-- 前两类的持票人是普通持票人或回头背书中向前手求偿的背书人。
    后两类只检查第 69 条列明的关系，不推断其余组合。 -/
inductive Target where
  | drawer
  | priorEndorser
  | drawerHolderVsPrior
  | endorserHolderVsLater
  deriving DecidableEq, Repr

inductive Gate where
  | noTrigger
  | review
  | excludedByPosition
  | lost
  | notBarred
  deriving DecidableEq, Repr

def screen (event : Event) (target : Target) (proof : Record) : Gate :=
  match target with
  | .drawerHolderVsPrior | .endorserHolderVsLater => .excludedByPosition
  | _ =>
    match event with
    | .noGround => .noTrigger
    | .unknown => .review
    | _ => match target, evidence event proof with
      | .priorEndorser, .failed => .lost
      | .priorEndorser, .unverified => .review
      | _, _ => .notBarred

theorem position_iff (e : Event) (t : Target) (p : Record) :
    screen e t p = .excludedByPosition ↔
      t = .drawerHolderVsPrior ∨ t = .endorserHolderVsLater := by
  cases t <;> cases e <;> simp [screen] <;> grind

theorem loss_iff (e : Event) (t : Target) (p : Record) :
    screen e t p = .lost ↔
      e ≠ .noGround ∧ e ≠ .unknown ∧ t = .priorEndorser ∧ p = .failureEstablished := by
  rw [← evidence_failed_iff e p]
  cases t <;> cases e <;> simp [screen] <;> grind

theorem prior_review_iff (e : Event) (p : Record) :
    screen e .priorEndorser p = .review ↔
      e = .unknown ∨ (e ≠ .noGround ∧ evidence e p = .unverified) := by
  cases e <;> simp [screen] <;> grind

/-- 最高法票据纠纷规定第 18 条。证明瑕疵对两个相对人效果不同。
    对出票人不失权并不免除持票人对追索事由等事实的证明责任。 -/
theorem drawer_exception (e : Event) (h : e ≠ .noGround) (k : e ≠ .unknown) :
    screen e .priorEndorser .failureEstablished = .lost ∧
    screen e .drawer .failureEstablished = .notBarred := by
  cases e <;> simp_all [screen, evidence]

/-- 第 68 条第 2、3 款。仅对仍未获清偿且已核明身份的相对人逐一筛选。
    输入为任意顺序的候选人，可含已被追索但未清偿者。输出不叠加连带债务。 -/
def eligible (e : Event) (p : Record) (candidates : List (Nat × Target)) : List (Nat × Target) :=
  candidates.filter fun pair => screen e pair.2 p == .notBarred

theorem eligible_iff (e : Event) (p : Record) (xs : List (Nat × Target)) (i : Nat) (t : Target) :
    (i, t) ∈ eligible e p xs ↔
      (i, t) ∈ xs ∧ e ≠ .noGround ∧ e ≠ .unknown ∧
      (t = .drawer ∨ (t = .priorEndorser ∧ evidence e p = .adequate)) := by
  simp only [eligible, List.mem_filter, beq_iff_eq]
  cases t <;> cases e <;> simp [screen] <;> cases p <;> simp [evidence]

theorem order_independent (e : Event) (p : Record) (xs ys : List (Nat × Target))
    (h : xs.Perm ys) : (eligible e p xs).Perm (eligible e p ys) :=
  h.filter _

theorem additional_targets (e : Event) (p : Record) (xs ys : List (Nat × Target)) :
    eligible e p (xs ++ ys) = eligible e p xs ++ eligible e p ys := by
  simp [eligible]

/-- 第 70、71 条第 1 款。仅限到期全额拒付且已确认应付的情形。
    两段利息分别按票款和已清偿全部金额核定。 -/
structure Charges where
  face : Nat
  interest : Nat
  evidenceCost : Nat
  noticeCost : Nat
  deriving Repr

def Charges.total (c : Charges) : Nat := c.face + c.interest + c.evidenceCost + c.noticeCost

def initial (c : Charges) : Option Nat :=
  if c.face = 0 then none else some c.total

theorem initial_pending_iff (c : Charges) : initial c = none ↔ c.face = 0 := by
  simp [initial]

theorem initial_bounds (c : Charges) (x : Nat) (h : initial c = some x) :
    0 < c.face ∧ c.face ≤ x ∧
    (x = c.face ↔ c.interest = 0 ∧ c.evidenceCost = 0 ∧ c.noticeCost = 0) := by
  unfold initial Charges.total at h
  split at h <;> simp_all <;> omega

/-- 只接受依第 70 条全部清偿且金额相符的记录。第二次仅另计新利息和新通知费。 -/
def further (c : Charges) (settled : Option Nat) (interest notice : Nat) : Option Nat :=
  if c.face = 0 ∨ settled ≠ some c.total then none else some (c.total + interest + notice)

theorem further_pending_iff (c : Charges) (s : Option Nat) (i n : Nat) :
    further c s i n = none ↔ c.face = 0 ∨ s ≠ some c.total := by
  unfold further
  split <;> simp_all

theorem further_iff (c : Charges) (s : Option Nat) (i n y : Nat) :
    further c s i n = some y ↔
      0 < c.face ∧ s = some c.total ∧ y = c.total + i + n := by
  unfold further
  split <;> grind

theorem full_payment_link (c : Charges) (s i n y : Nat) :
    further c (some s) i n = some y ↔ initial c = some s ∧ y = s + i + n := by
  rw [further_iff]
  unfold initial
  split <;> grind

theorem no_double_count (c : Charges) (s : Option Nat) (i n y : Nat)
    (h : further c s i n = some y) :
    y - (c.face + c.interest + c.noticeCost + i + n) = c.evidenceCost ∧ c.face ≤ y := by
  obtain ⟨_, _, h'⟩ := (further_iff ..).mp h
  unfold Charges.total at h'
  omega

/-- 再追索的通知费每多一分则总额增加一分，新增两项均为零才与首次清偿额相等。 -/
theorem further_step (c : Charges) (hc : 0 < c.face) (i n : Nat) :
    further c (some c.total) i (n + 1) = (further c (some c.total) i n).map (· + 1) ∧
    (further c (some c.total) i n = some c.total ↔ i = 0 ∧ n = 0) := by
  simp [further, Nat.ne_of_gt hc, Nat.add_assoc] <;> omega

example : eligible .refusedPaymentAtMaturity .failureEstablished
    [(1, .priorEndorser), (2, .drawer)] = [(2, .drawer)] := by decide

example : screen .declaredBankruptBefore .priorEndorser .cessationPenalty = .review := by decide

example : further ⟨100, 3, 4, 2⟩ (some 109) 5 1 = some 115 := by decide

end CnLaw.Semantics.BillSettlement
