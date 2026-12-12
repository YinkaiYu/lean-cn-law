import CnLaw.Kernel.Basic

/-!
票据法（2004 年修正）第 33、43、45–48 条。境内普通纸质汇票的转让背书、承兑和票据保证。
核验限这些条款中的条件效力与保证记载补充。法源和适用范围见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.BillActs

/-- 本模型以外的要件，包括汇票及行为范围，由外部核实。 -/
inductive OtherRequirements where
  | verified | unverified | outsideModel
  deriving Repr, DecidableEq

inductive Condition where
  | absent | attached | unknown
  deriving Repr, DecidableEq

inductive EndorsementEffect where
  | outsideModel | needEvidence | inconsistentAmounts
  | invalidPartial | invalidSplit | endorsed | conditionWithoutBillEffect
  deriving Repr, DecidableEq

/-- 第 33 条。金额以整数分计。列表按不同受让人分别记载本次背书的转让金额；
    受让人身份、归并同一受让人与金额核对属于外部事实。 -/
def assessEndorsement (other : OtherRequirements) (face : Nat) (allocations : List Nat)
    (condition : Condition) : EndorsementEffect :=
  match other with
  | .outsideModel => .outsideModel
  | .unverified => .needEvidence
  | .verified =>
    if face = 0 ∨ allocations = [] ∨ 0 ∈ allocations ∨ face < allocations.sum then
      .inconsistentAmounts
    else match allocations with
      | [] => .inconsistentAmounts
      | [amount] =>
        if amount < face then .invalidPartial
        else match condition with
          | .absent => .endorsed
          | .attached => .conditionWithoutBillEffect
          | .unknown => .needEvidence
      | _ :: _ :: _ => .invalidSplit

theorem endorsement_scope (face : Nat) (allocations : List Nat) (condition : Condition) :
    assessEndorsement .outsideModel face allocations condition = .outsideModel ∧
    assessEndorsement .unverified face allocations condition = .needEvidence := by
  exact ⟨rfl, rfl⟩

theorem inconsistent_endorsement_amounts (face : Nat) (allocations : List Nat)
    (condition : Condition)
    (h : face = 0 ∨ allocations = [] ∨ 0 ∈ allocations ∨ face < allocations.sum) :
    assessEndorsement .verified face allocations condition = .inconsistentAmounts := by
  simp [assessEndorsement, h]

theorem partial_endorsement (face amount : Nat) (condition : Condition)
    (positive : 0 < amount) (partialAmount : amount < face) :
    assessEndorsement .verified face [amount] condition = .invalidPartial := by
  have facePos : face ≠ 0 := by omega
  have amountPos : amount ≠ 0 := by omega
  simp [assessEndorsement, facePos, Ne.symm amountPos, Nat.not_lt.mpr (Nat.le_of_lt partialAmount),
    partialAmount]

theorem split_endorsement (face first second : Nat) (rest : List Nat) (condition : Condition)
    (facePos : face ≠ 0) (positive : 0 ∉ first :: second :: rest)
    (within : (first :: second :: rest).sum ≤ face) :
    assessEndorsement .verified face (first :: second :: rest) condition = .invalidSplit := by
  have bounded := Nat.not_lt.mpr within
  simp only [assessEndorsement, facePos, List.cons_ne_nil, positive, bounded,
    or_self, ite_false]

theorem full_endorsement (face : Nat) (positive : 0 < face) :
    assessEndorsement .verified face [face] .absent = .endorsed ∧
    assessEndorsement .verified face [face] .attached = .conditionWithoutBillEffect ∧
    assessEndorsement .verified face [face] .unknown = .needEvidence := by
  have nonzero : face ≠ 0 := by omega
  simp [assessEndorsement, nonzero, Ne.symm nonzero]

theorem one_cent_short (face : Nat) (positive : 1 < face) (condition : Condition) :
    assessEndorsement .verified face [face - 1] condition = .invalidPartial := by
  exact partial_endorsement _ _ _ (by omega) (by omega)

inductive AcceptanceEffect where
  | outsideModel | needEvidence | accepted | deemedRefused
  deriving Repr, DecidableEq

/-- 第 43 条。评价付款人表示承兑时所附条件的效力。 -/
def assessAcceptance : OtherRequirements → Condition → AcceptanceEffect
  | .outsideModel, _ => .outsideModel
  | .unverified, _ => .needEvidence
  | .verified, .unknown => .needEvidence
  | .verified, .absent => .accepted
  | .verified, .attached => .deemedRefused

theorem acceptance_effects (other : OtherRequirements) (condition : Condition) :
    assessAcceptance other condition = .deemedRefused ↔
      other = .verified ∧ condition = .attached := by
  cases other <;> cases condition <;> decide

theorem acceptance_scope (condition : Condition) :
    assessAcceptance .outsideModel condition = .outsideModel ∧
    assessAcceptance .unverified condition = .needEvidence ∧
    assessAcceptance .verified .unknown = .needEvidence := by
  exact ⟨rfl, rfl, rfl⟩

/-- 本票据保证的记载载体。票外合同仅标识本模型的适用边界。 -/
inductive GuaranteeForm where
  | onBill | onAllonge | separateContractOnly | unknown
  deriving Repr, DecidableEq

/-- 日期或名称的证据状态。已确认空白才触发第 47 条的补充规则。 -/
inductive FieldEvidence (α : Type) where
  | recorded (value : α) | blank | unknown
  deriving Repr, DecidableEq

inductive AcceptanceStatus where
  | accepted | unaccepted | unknown
  deriving Repr, DecidableEq

inductive GuaranteedParty where
  | named (name : String) | acceptor | drawer
  deriving Repr, DecidableEq

inductive Resolution (α : Type) where
  | determined (value : α) | needEvidence | inconsistentEvidence
  deriving Repr, DecidableEq

inductive GuaranteeCheck where
  | outsideModel | needEvidence
  | checked (party : Resolution GuaranteedParty) (guaranteeDay : Resolution Nat)
  deriving Repr, DecidableEq

/-- 第 45–47 条的输入。other 核实身份适格和第 46 条第（一）、（二）、（五）项等。
    保证记载位置依《票据管理实施办法》第 23 条和《支付结算办法》第 35 条另核，补充结果不能证明位置合规。
    日期是同一日历原点的连续日序，issueDay 的 none 表示出票日期证据缺失。 -/
structure Guarantee where
  other : OtherRequirements
  form : GuaranteeForm
  party : FieldEvidence String
  guaranteeDay : FieldEvidence Nat
  issueDay : Option Nat
  acceptance : AcceptanceStatus
  deriving Repr

private def guaranteedParty : FieldEvidence String → AcceptanceStatus → Resolution GuaranteedParty
  | .recorded name, _ =>
    if name = "" then .inconsistentEvidence else .determined (.named name)
  | .blank, .accepted => .determined .acceptor
  | .blank, .unaccepted => .determined .drawer
  | .blank, .unknown => .needEvidence
  | .unknown, _ => .needEvidence

/-- 明载日早于已知出票日时提示复核日期证据。此提示不判断保证效力。 -/
private def guaranteeDate : FieldEvidence Nat → Option Nat → Resolution Nat
  | .recorded day, some issueDay =>
    if day < issueDay then .inconsistentEvidence else .determined day
  | .recorded day, none => .determined day
  | .blank, some issueDay => .determined issueDay
  | _, _ => .needEvidence

/-- 分别核验两个记载项目，一个项目待核时仍可报告另一个项目。 -/
def checkGuarantee (g : Guarantee) : GuaranteeCheck :=
  match g.other, g.form with
  | .outsideModel, _ | _, .separateContractOnly => .outsideModel
  | .verified, .onBill | .verified, .onAllonge =>
    .checked (guaranteedParty g.party g.acceptance) (guaranteeDate g.guaranteeDay g.issueDay)
  | _, _ => .needEvidence

inductive GuaranteeConditionEffect where
  | outsideModel | needEvidence | unchangedLiability
  deriving Repr, DecidableEq

/-- 第 48 条。结论仅指条件对保证责任的影响。两个补充项目均已核实才进入此步。 -/
def assessGuaranteeCondition (g : Guarantee) (_condition : Condition) : GuaranteeConditionEffect :=
  match checkGuarantee g with
  | .outsideModel => .outsideModel
  | .checked (.determined _) (.determined _) => .unchangedLiability
  | _ => .needEvidence

theorem separate_contract_outside (g : Guarantee) (condition : Condition) :
    checkGuarantee {g with form := .separateContractOnly} = .outsideModel ∧
    assessGuaranteeCondition {g with form := .separateContractOnly} condition = .outsideModel := by
  cases g.other <;> simp [assessGuaranteeCondition, checkGuarantee, *]

theorem insufficient_guarantee_basis (g : Guarantee) (condition : Condition)
    (h : g.form ≠ .separateContractOnly) :
    checkGuarantee {g with other := .unverified} = .needEvidence ∧
    assessGuaranteeCondition {g with other := .unverified} condition = .needEvidence := by
  cases hf : g.form <;> simp_all [assessGuaranteeCondition, checkGuarantee]

theorem guarantee_unknown_form (g : Guarantee) (condition : Condition) :
    checkGuarantee {g with other := .verified, form := .unknown} = .needEvidence ∧
    assessGuaranteeCondition {g with other := .verified, form := .unknown} condition = .needEvidence := by
  exact ⟨rfl, rfl⟩

theorem guarantee_condition_unchanged (g : Guarantee) (party : GuaranteedParty) (day : Nat)
    (h : checkGuarantee g = .checked (.determined party) (.determined day))
    (condition : Condition) :
    assessGuaranteeCondition g condition = .unchangedLiability := by
  simp [assessGuaranteeCondition, h]

/-- 任何日期证据的替换只影响日期项目。 -/
theorem guarantee_date_independent (g : Guarantee) (date : FieldEvidence Nat) (issue : Option Nat)
    (h : g.other = .verified) (form : g.form = .onBill ∨ g.form = .onAllonge) :
    (∃ party oldDay newDay,
      checkGuarantee g = .checked party oldDay ∧
      checkGuarantee {g with guaranteeDay := date, issueDay := issue} = .checked party newDay) := by
  refine ⟨guaranteedParty g.party g.acceptance, guaranteeDate g.guaranteeDay g.issueDay,
    guaranteeDate date issue, ?_, ?_⟩ <;>
    obtain hf | hf := form <;> simp [checkGuarantee, h, hf]

theorem explicit_guaranteed_party (g : Guarantee) (name : String) (status : AcceptanceStatus)
    (h : g.other = .verified) (form : g.form = .onBill ∨ g.form = .onAllonge)
    (nonempty : name ≠ "") :
    ∃ day, checkGuarantee {g with party := .recorded name, acceptance := status} =
      .checked (.determined (.named name)) day := by
  exact ⟨guaranteeDate g.guaranteeDay g.issueDay, by
    obtain hf | hf := form <;> simp [checkGuarantee, h, hf, guaranteedParty, nonempty]⟩

theorem blank_guaranteed_party (g : Guarantee) (h : g.other = .verified)
    (form : g.form = .onBill ∨ g.form = .onAllonge) :
    ∃ day,
      checkGuarantee {g with party := .blank, acceptance := .accepted} =
        .checked (.determined .acceptor) day ∧
      checkGuarantee {g with party := .blank, acceptance := .unaccepted} =
        .checked (.determined .drawer) day ∧
      checkGuarantee {g with party := .blank, acceptance := .unknown} =
        .checked .needEvidence day := by
  exact ⟨guaranteeDate g.guaranteeDay g.issueDay, by
    obtain hf | hf := form <;> simp [checkGuarantee, h, hf, guaranteedParty]⟩

theorem unknown_guaranteed_party (g : Guarantee) (h : g.other = .verified)
    (form : g.form = .onBill ∨ g.form = .onAllonge) :
    ∃ day, checkGuarantee {g with party := .unknown} = .checked .needEvidence day := by
  exact ⟨guaranteeDate g.guaranteeDay g.issueDay, by
    obtain hf | hf := form <;> simp [checkGuarantee, h, hf, guaranteedParty]⟩

theorem blank_guarantee_date (g : Guarantee) (issue : Nat) (h : g.other = .verified)
    (form : g.form = .onBill ∨ g.form = .onAllonge) :
    ∃ party,
      checkGuarantee {g with guaranteeDay := .blank, issueDay := some issue} =
        .checked party (.determined issue) ∧
      checkGuarantee {g with guaranteeDay := .blank, issueDay := none} =
        .checked party .needEvidence ∧
      checkGuarantee {g with guaranteeDay := .unknown, issueDay := some issue} =
        .checked party .needEvidence := by
  exact ⟨guaranteedParty g.party g.acceptance, by
    obtain hf | hf := form <;> simp [checkGuarantee, h, hf, guaranteeDate]⟩

theorem recorded_guarantee_date (g : Guarantee) (issue day : Nat) (h : g.other = .verified)
    (form : g.form = .onBill ∨ g.form = .onAllonge) :
    ∃ party,
      checkGuarantee {g with guaranteeDay := .recorded day, issueDay := some issue} =
        .checked party (if day < issue then .inconsistentEvidence else .determined day) ∧
      checkGuarantee {g with guaranteeDay := .recorded issue, issueDay := some issue} =
        .checked party (.determined issue) ∧
      checkGuarantee {g with guaranteeDay := .recorded day, issueDay := none} =
        .checked party (.determined day) := by
  exact ⟨guaranteedParty g.party g.acceptance, by
    obtain hf | hf := form <;> simp [checkGuarantee, h, hf, guaranteeDate]⟩

theorem empty_recorded_name (g : Guarantee) (h : g.other = .verified)
    (form : g.form = .onBill ∨ g.form = .onAllonge) :
    ∃ day, checkGuarantee {g with party := .recorded ""} = .checked .inconsistentEvidence day := by
  exact ⟨guaranteeDate g.guaranteeDay g.issueDay, by
    obtain hf | hf := form <;> simp [checkGuarantee, h, hf, guaranteedParty]⟩

private def sampleGuarantee : Guarantee := ⟨.verified, .onBill, .blank, .blank, some 20, .accepted⟩

example : assessEndorsement .verified 10_000_000 [10_000_000] .attached =
    .conditionWithoutBillEffect := by decide
example : assessAcceptance .verified .attached = .deemedRefused := by decide
example : assessGuaranteeCondition sampleGuarantee .attached = .unchangedLiability := by decide
example : assessEndorsement .verified 10_000_000 [6_000_000] .attached = .invalidPartial := by decide
example : assessEndorsement .verified 10_000_000 [6_000_000, 4_000_000] .attached = .invalidSplit := by decide
example : checkGuarantee sampleGuarantee = .checked (.determined .acceptor) (.determined 20) := by decide
example : checkGuarantee {sampleGuarantee with acceptance := .unaccepted} =
    .checked (.determined .drawer) (.determined 20) := by decide
example : checkGuarantee {sampleGuarantee with acceptance := .unknown} =
    .checked .needEvidence (.determined 20) := by decide
example : checkGuarantee {sampleGuarantee with form := .separateContractOnly} = .outsideModel := by decide

example : assessEndorsement .verified 1 [1] .unknown = .needEvidence := by decide
example : assessEndorsement .verified 1 [1, 1] .absent = .inconsistentAmounts := by decide
example : checkGuarantee {sampleGuarantee with party := .unknown, guaranteeDay := .recorded 19} =
    .checked .needEvidence .inconsistentEvidence := by decide
example : checkGuarantee {sampleGuarantee with
    form := .onAllonge, party := .recorded "背书人甲",
    acceptance := .unknown, guaranteeDay := .unknown} =
    .checked (.determined (.named "背书人甲")) .needEvidence := by decide

def demoOutput : IO Unit := do
  let condition := Condition.attached
  let face := 10_000_000
  let endorsement := assessEndorsement .verified face [face] condition
  let acceptance := assessAcceptance .verified condition
  let guarantee := assessGuaranteeCondition sampleGuarantee condition
  IO.println s!"Bill acts with a condition: endorsement={repr endorsement}, acceptance={repr acceptance}, guarantee={repr guarantee}"
  let partialTransfer := assessEndorsement .verified face [6_000_000] condition
  let splitTransfer := assessEndorsement .verified face [6_000_000, 4_000_000] condition
  IO.println s!"Endorsement of CNY 60,000 out of 100,000={repr partialTransfer}, split as CNY 60,000 and 40,000={repr splitTransfer}"
  let accepted := checkGuarantee sampleGuarantee
  let unaccepted := checkGuarantee {sampleGuarantee with acceptance := .unaccepted}
  let unknown := checkGuarantee {sampleGuarantee with acceptance := .unknown}
  IO.println s!"Blank guaranteed party and date: accepted={repr accepted}, unaccepted={repr unaccepted}, acceptance unknown={repr unknown}"
  let contract := checkGuarantee {sampleGuarantee with form := .separateContractOnly}
  IO.println s!"Separate guarantee contract only: {repr contract}"

end CnLaw.Semantics.BillActs
