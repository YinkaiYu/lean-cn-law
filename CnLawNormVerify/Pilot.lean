import CnLawNational.N.CivilCommercial.S001
import CnLawNational.N.Constitution.S001
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.PrescriptionSuspensionWindow

/-! Local #1023 pilot. Only this test imports both libraries.
The edition is explicitly declared by the caller's checked dataset adapter, not inferred
from Sec.id. A shared position retrieves candidates; it never asserts equivalent meaning.
-/
namespace NormSemanticsPilot

open CnLaw

structure Provision where
  law : String
  edition : String
  article : ArticleId
  paragraph : String
  deriving DecidableEq, Repr

structure Snapshot where
  law : String
  edition : String
  items : List Item

inductive Lookup where
  | unavailableEdition
  | missingPosition
  | ambiguousPosition
  | unreadPosition
  | found (rules : List Norm)
  deriving DecidableEq, Repr

def lookup (p : Provision) (s : Snapshot) : Lookup :=
  if p.law != s.law || p.edition != s.edition then .unavailableEdition
  else
    match s.items.filter (fun i =>
      i.loc.valid && i.loc.sec.lawId == p.law &&
      i.loc.sec.articleId == p.article && i.loc.path == p.paragraph) with
    | [] => .missingPosition
    | [i] => if i.read then .found i.rules else .unreadPosition
    | _ => .ambiguousPosition

def civilCode : Snapshot :=
  ⟨"cn_03_001", "2020-05-28", CnLawNational.N.CivilCommercial.S001.items⟩

def constitution : Snapshot :=
  ⟨"cn_01_001", "2018-03-11", CnLawNational.N.Constitution.S001.items⟩

def art192p1 : Provision := ⟨civilCode.law, civilCode.edition, ⟨192, 0⟩, "1"⟩
def art192p2 : Provision := ⟨civilCode.law, civilCode.edition, ⟨192, 0⟩, "2"⟩
def art194p1 : Provision := ⟨civilCode.law, civilCode.edition, ⟨194, 0⟩, "1"⟩
def art194p2 : Provision := ⟨civilCode.law, civilCode.edition, ⟨194, 0⟩, "2"⟩
def art34 : Provision := ⟨constitution.law, constitution.edition, ⟨34, 0⟩, "1"⟩

def kinds : Lookup → Option (List NKind)
  | .found rs => some (rs.map Norm.kind)
  | _ => none

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- These tests search by the provision, never by generated item number.
example : kinds (lookup art192p1 civilCode) = some [.right] := by decide
example : kinds (lookup art192p2 civilCode) = some [.prohibition, .prohibition] := by decide
example : kinds (lookup art194p2 civilCode) = some [.procedure] := by decide
example : kinds (lookup art34 constitution) = some [.right] := by decide
example : lookup { art192p1 with edition := "missing-edition" } civilCode =
    .unavailableEdition := by decide
example : lookup { art192p1 with paragraph := "222" } civilCode =
    .missingPosition := by decide

-- Preserving an open-list marker in text does not make it a typed condition.
example : (match lookup art194p1 civilCode with
  | .found [r] => r.cond.contains "因不可抗力等障碍不能行使请求权"
  | _ => false) = true := by decide

-- Use the actual after-expiry model directly; do not define a second general Rule.
open CnLaw.Semantics.CivilTimeLimits (afterExpiry)

theorem baselineDefense_certified : afterExpiry false false = .defenseAvailable :=
  rfl

theorem barRecovery_certified (agreed : Bool) :
    afterExpiry agreed true = .noRecoveryOfPerformance := rfl

theorem barDefense_under_case_split : afterExpiry true false = .agreementBarsDefense := rfl

theorem noLimitationsDefense_certified (performed : Bool) :
    afterExpiry true performed ≠ .defenseAvailable := by
  cases performed <;> decide

-- The one-outcome enum prioritizes recovery when both facts hold.
theorem barDefense_not_certified_by_outcome_alone :
    afterExpiry true true ≠ .agreementBarsDefense := by decide

-- Art. 194(2): reuse the actual theorem; a 180-day offset does not model every
-- six-calendar-month interval (e.g. 11 March to 11 September totals 184 days).
example : CnLaw.Semantics.PrescriptionSuspensionWindow.effectiveExpiry ⟨0, 210, some ⟨100, some 1000⟩⟩ =
    some (1000 + 180) := CnLaw.Semantics.PrescriptionSuspensionWindow.art194_expiry_after_clearing 0 210 100 1000 (by decide)

example : (31 + 30 + 31 + 30 + 31 + 31 : Nat) ≠ CnLaw.Semantics.PrescriptionSuspensionWindow.sixMonthsDays := by decide


end NormSemanticsPilot
