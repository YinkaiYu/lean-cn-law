import CnLaw.Generated.CivilCommercial.CivilCodeSuccession
import CnLaw.Generated.CivilCommercial.CivilCodeSuccessionInterp1
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-!
# 继承人放弃继承的效力和反悔

《民法典》第1121、1124条第一款与继承编解释（一）第32至37条，均自2021年1月1日起施行。
限已确定继承人身份、具有相应行为能力、意思真实且无其他效力障碍的一次明确表示。
沉默、受遗赠人和遗产税债另行判断。事序号表示已核实的先后，不能用同日推定先后。
-/

namespace CnLaw.Semantics.HeirRenunciation

open Generated

theorem sources :
    [CivilCodeSuccession.sec_1121, CivilCodeSuccession.sec_1124,
     CivilCodeSuccessionInterp1.sec_32, CivilCodeSuccessionInterp1.sec_33,
     CivilCodeSuccessionInterp1.sec_34, CivilCodeSuccessionInterp1.sec_35,
     CivilCodeSuccessionInterp1.sec_36, CivilCodeSuccessionInterp1.sec_37].all
      (fun s => (TextPosition.ofPath? corpusDigest? s [1]).isSome) = true := by decide

inductive Recipient where
  | administrator | otherHeir | other
  deriving DecidableEq, Repr

inductive Form where
  | written (recipient : Recipient)
  | oralToCourt (inLitigation recorded signedByHeir : Bool)
  | other
  deriving DecidableEq, Repr

def documented : Form → Bool
  | .written .administrator | .written .otherHeir => true
  | .oralToCourt suit recorded signed => suit && recorded && signed
  | _ => false

/-- 分割和处理分别核实。已处理但尚未分割等情形留待另核。 -/
inductive Stage where
  | beforeBoth | afterDivision | otherOrUncertain
  deriving DecidableEq, Repr

structure Declaration where
  opening : Nat
  stated : Nat
  stage : Stage
  form : Form
  /-- 因本次放弃而不能履行法定义务。none 表示因果关系待核。 -/
  preventsDuty : Option Bool
  deriving Repr

inductive Effect where
  | fromOpening (time : Nat)
  | premature
  | ownershipOnly
  | formNotEstablished
  | invalidForDuty
  | unresolved
  deriving DecidableEq, Repr

/-- 第35条的所有权分支只识别表示的对象，不判断放弃所有权是否生效。 -/
def assess (d : Declaration) : Effect :=
  if d.stated < d.opening then .premature
  else if d.stated = d.opening then .unresolved
  else match d.stage with
    | .afterDivision => .ownershipOnly
    | .otherOrUncertain => .unresolved
    | .beforeBoth =>
      if documented d.form then
        match d.preventsDuty with
        | some true => .invalidForDuty
        | some false => .fromOpening d.opening
        | none => .unresolved
      else .formNotEstablished

theorem written_iff (r : Recipient) :
    documented (.written r) = true ↔ r = .administrator ∨ r = .otherHeir := by
  cases r <;> decide

theorem oral_iff (suit recorded signed : Bool) :
    documented (.oralToCourt suit recorded signed) = true ↔
      suit = true ∧ recorded = true ∧ signed = true := by
  simp [documented, and_assoc]

/-- 有效放弃的时点由继承开始决定，不能改用作出表示的时点。 -/
theorem effective_iff (d : Declaration) (t : Nat) :
    assess d = .fromOpening t ↔ d.opening < d.stated ∧ d.stage = .beforeBoth ∧
      documented d.form = true ∧ d.preventsDuty = some false ∧ t = d.opening := by
  unfold assess
  grind

theorem incomplete_form_iff (d : Declaration) :
    assess d = .formNotEstablished ↔ d.opening < d.stated ∧
      d.stage = .beforeBoth ∧ documented d.form = false := by
  unfold assess
  grind

theorem duty_invalid_iff (d : Declaration) :
    assess d = .invalidForDuty ↔ d.opening < d.stated ∧ d.stage = .beforeBoth ∧
      documented d.form = true ∧ d.preventsDuty = some true := by
  unfold assess
  grind

theorem ownership_iff (d : Declaration) :
    assess d = .ownershipOnly ↔ d.opening < d.stated ∧ d.stage = .afterDivision := by
  unfold assess
  grind

theorem opening_boundary (d : Declaration) :
    (assess d = .premature ↔ d.stated < d.opening) ∧
    (d.stated = d.opening → assess d = .unresolved) := by
  unfold assess
  grind

theorem uncertain_iff (d : Declaration) :
    assess d = .unresolved ↔ d.stated = d.opening ∨ d.opening < d.stated ∧
      (d.stage = .otherOrUncertain ∨
       d.stage = .beforeBoth ∧ documented d.form = true ∧ d.preventsDuty = none) := by
  unfold assess
  grind

/-- 在反悔时另核遗产处理状态。诉讼是否在进行也以该时点为准。 -/
inductive Handling where
  | before | underway | complete | unknown
  deriving DecidableEq, Repr

inductive Response where
  | courtDiscretion | notRecognized | unresolved | noEstablishedWaiver
  deriving DecidableEq, Repr

/-- 限表示之后反悔。第36条两句同时涉及的情形交回法院另核。 -/
def reconsider (d : Declaration) (h : Handling) (inSuit : Bool) : Response :=
  match assess d with
  | .fromOpening _ =>
    match h with
    | .before => .courtDiscretion
    | .underway => if inSuit then .courtDiscretion else .unresolved
    | .complete => if inSuit then .unresolved else .notRecognized
    | .unknown => .unresolved
  | _ => .noEstablishedWaiver

theorem reconsideration_iff (d : Declaration) (h : Handling) (suit : Bool) :
    reconsider d h suit = .courtDiscretion ↔
      assess d = .fromOpening d.opening ∧ (h = .before ∨ h = .underway ∧ suit = true) := by
  cases he : assess d with
  | fromOpening t =>
    have ht := ((effective_iff d t).mp he).2.2.2.2
    cases h <;> cases suit <;> simp [reconsider, he, ht]
  | _ => simp [reconsider, he]

theorem refusal_iff (d : Declaration) (h : Handling) (suit : Bool) :
    reconsider d h suit = .notRecognized ↔
      assess d = .fromOpening d.opening ∧ h = .complete ∧ suit = false := by
  cases he : assess d with
  | fromOpening t =>
    have ht := ((effective_iff d t).mp he).2.2.2.2
    cases h <;> cases suit <;> simp [reconsider, he, ht]
  | _ => simp [reconsider, he]

theorem no_established_waiver (d : Declaration) (h : Handling) (suit : Bool) :
    reconsider d h suit = .noEstablishedWaiver ↔ ∀ t, assess d ≠ .fromOpening t := by
  cases he : assess d <;> cases h <;> cases suit <;> simp [reconsider, he]

theorem overlap_pending (d : Declaration) (t : Nat) (h : assess d = .fromOpening t) :
    reconsider d .complete true = .unresolved := by
  simp [reconsider, h]

private def hearing (signed : Bool) (duty : Option Bool) : Declaration :=
  ⟨2, 5, .beforeBoth, .oralToCourt true true signed, duty⟩

theorem hearing_examples :
    assess (hearing true (some false)) = .fromOpening 2 ∧
    assess (hearing false (some false)) = .formNotEstablished ∧
    assess (hearing true (some true)) = .invalidForDuty ∧
    reconsider (hearing true (some false)) .complete true = .unresolved := by decide

def demoOutput : IO Unit := do
  let effect := fun d => match assess d with
    | .fromOpening t => s!"追溯至时点{t}"
    | .formNotEstablished => "形式未证实"
    | .invalidForDuty => "放弃无效"
    | _ => "另核"
  let valid := hearing true (some false)
  let change := fun h => match reconsider valid h false with
    | .courtDiscretion => "由法院决定"
    | .notRecognized => "不予承认"
    | _ => "另核"
  IO.println s!"继承于时点2开始，时点5庭上口头放弃，已作笔录。本人签名则{effect valid}，缺签名则{effect (hearing false (some false))}，签名但因放弃不能履行法定义务则{effect (hearing true (some true))}。"
  IO.println s!"    - 有效放弃后在诉讼外反悔，遗产处理前{change .before}，处理后{change .complete}。"

end CnLaw.Semantics.HeirRenunciation
