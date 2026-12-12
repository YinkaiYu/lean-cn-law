import CnLawNational.S.CivilCommercial.S019
import CnLaw.Semantics.CivilCommercial.Contracts.FormationTiming

/-!
《电子签名法》第二章（2019-04-23 修正）与《民法典》第 137 条第 2 款。
以同一份数据电文为单位。时间按同一时区的日序记录，零为有效日，日内先后已核定。
第 11 条接收日和第 137 条意思表示生效日分别计算，约定逐项适用。
-/
namespace CnLaw.Semantics.DataMessage

open CnLawNational.S.CivilCommercial.S019 in
theorem source_locations :
    s_4.live "1" ∧ s_5.live "1" ∧ s_6.live "1" ∧ s_7.live "1" ∧ s_8.live "1" ∧
    s_9.live "1" ∧ s_9.live "2" ∧ s_10.live "1" ∧ s_11.live "1" ∧ s_11.live "2" ∧
    s_11.live "3" ∧ s_12.live "1" ∧ s_12.live "2" := by
  decide

/-- 第 4 条的有形表现与第 5、6 条的有效表现分别认定。完整性已按第 5 条
第 2 项排除增加背书及法定形式变化本身的影响。 -/
structure Document where
  tangible : Bool
  effectiveDisplay : Bool
  retrievable : Bool
  integritySinceFinal : Bool
  sameFormat : Bool
  faithfulConversion : Bool
  senderIdentifiable : Bool
  recipientIdentifiable : Bool
  sendTimeIdentifiable : Bool
  receiptTimeIdentifiable : Bool
  deriving Repr

def written (d : Document) : Bool := d.tangible && d.retrievable

def original (d : Document) : Bool :=
  d.effectiveDisplay && d.retrievable && d.integritySinceFinal

def preserved (d : Document) : Bool :=
  d.effectiveDisplay && d.retrievable && (d.sameFormat || d.faithfulConversion) &&
    d.senderIdentifiable && d.recipientIdentifiable &&
    d.sendTimeIdentifiable && d.receiptTimeIdentifiable

theorem written_iff (d : Document) :
    written d = true ↔ d.tangible = true ∧ d.retrievable = true := by
  simp [written]

theorem original_iff (d : Document) :
    original d = true ↔ d.effectiveDisplay = true ∧ d.retrievable = true ∧
      d.integritySinceFinal = true := by
  simp [original, and_assoc]

theorem preserved_iff (d : Document) :
    preserved d = true ↔ d.effectiveDisplay = true ∧ d.retrievable = true ∧
      (d.sameFormat = true ∨ d.faithfulConversion = true) ∧ d.senderIdentifiable = true ∧
      d.recipientIdentifiable = true ∧ d.sendTimeIdentifiable = true ∧
      d.receiptTimeIdentifiable = true := by
  simp [preserved, and_assoc]

theorem original_without_receipt_time (d : Document) (h : original d = true) :
    original {d with receiptTimeIdentifiable := false} = true ∧
    preserved {d with receiptTimeIdentifiable := false} = false := by
  exact ⟨h, by simp [preserved]⟩

/-- 第 7、8 条。记录是否仅因载体拒证、是否已考虑各因素，不作真实性评分。 -/
structure EvidenceReview where
  refusedOnlyForMedium : Bool
  assessedCreationStorageOrTransmission : Bool
  assessedIntegrityMethod : Bool
  assessedSenderIdentification : Bool
  consideredOtherRelevantFactors : Bool
  deriving Repr

def reviewed (e : EvidenceReview) : Bool :=
  !e.refusedOnlyForMedium && e.assessedCreationStorageOrTransmission &&
    e.assessedIntegrityMethod && e.assessedSenderIdentification && e.consideredOtherRelevantFactors

theorem reviewed_iff (e : EvidenceReview) :
    reviewed e = true ↔ e.refusedOnlyForMedium = false ∧
      e.assessedCreationStorageOrTransmission = true ∧ e.assessedIntegrityMethod = true ∧
      e.assessedSenderIdentification = true ∧ e.consideredOtherRelevantFactors = true := by
  simp [reviewed, and_assoc]

/-- 第 9 条。有约定时输入依约核定的归属结果。 -/
def attributed (authorized automatic approvedMethod matched : Bool) (agreed : Option Bool) : Bool :=
  agreed.getD (authorized || automatic || (approvedMethod && matched))

theorem attribution_iff (a b m v : Bool) :
    attributed a b m v none = true ↔ a = true ∨ b = true ∨ (m = true ∧ v = true) := by
  simp [attributed, or_assoc]

theorem agreed_attribution (a b m v g : Bool) : attributed a b m v (some g) = g := by
  rfl

/-- 第 10 条。需要确认的事由与发件人实际收到收讫确认的事实分开记录。 -/
structure Confirmation where
  byLaw : Bool
  byAdministrativeRegulation : Bool
  byAgreement : Bool
  confirmationReachedSender : Option Nat
  deriving Repr

def required (c : Confirmation) : Bool :=
  c.byLaw || c.byAdministrativeRegulation || c.byAgreement

def deemedByConfirmation (c : Confirmation) (day : Nat) : Bool :=
  c.confirmationReachedSender.any (· ≤ day)

theorem required_iff (c : Confirmation) :
    required c = true ↔ c.byLaw = true ∨ c.byAdministrativeRegulation = true ∨
      c.byAgreement = true := by
  simp [required, or_assoc]

theorem confirmation_iff (c : Confirmation) (day : Nat) :
    deemedByConfirmation c day = true ↔ ∃ t, c.confirmationReachedSender = some t ∧ t ≤ day := by
  cases h : c.confirmationReachedSender <;> simp [deemedByConfirmation, h]

/-- 第 11 条第 1、3 款。发送日的默认事实为进入发件人控制范围外的系统。 -/
def dispatch (outside agreed : Option Nat) : Option Nat := agreed.or outside

theorem dispatch_rules (outside : Option Nat) (agreed : Nat) :
    dispatch outside none = outside ∧ dispatch outside (some agreed) = some agreed := by
  exact ⟨rfl, rfl⟩

theorem dispatch_unknown (outside agreed : Option Nat) :
    dispatch outside agreed = none ↔ outside = none ∧ agreed = none := by
  cases agreed <;> simp [dispatch]

structure Entry where
  mailbox : Nat
  day : Nat
  deriving Repr

/-- 每个系统记录该电文首次进入该系统的核定日，不要求日志已按时间排序。 -/
def eligible (designated : Option Nat) (e : Entry) : Bool :=
  designated.all (· == e.mailbox)

def arrival (designated : Option Nat) (entries : List Entry) : Option Nat :=
  ((entries.filter (eligible designated)).map Entry.day).min?

theorem arrival_iff (s : Option Nat) (xs : List Entry) (t : Nat) :
    arrival s xs = some t ↔
      (∃ e ∈ xs, eligible s e = true ∧ e.day = t) ∧
      ∀ e ∈ xs, eligible s e = true → t ≤ e.day := by
  simp only [arrival, List.min?_eq_some_iff, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨e, ⟨he, good⟩, eq⟩, least⟩
    exact ⟨⟨e, he, good, eq⟩, fun v hv gv => least v.day ⟨v, ⟨hv, gv⟩, rfl⟩⟩
  · rintro ⟨⟨e, he, good, eq⟩, least⟩
    refine ⟨⟨e, ⟨he, good⟩, eq⟩, ?_⟩
    rintro _ ⟨v, ⟨hv, gv⟩, rfl⟩
    exact least v hv gv

theorem arrival_none (s : Option Nat) (xs : List Entry) :
    arrival s xs = none ↔ ∀ e ∈ xs, eligible s e = false := by
  simp [arrival, List.min?_eq_none_iff, List.filter_eq_nil_iff]

theorem designated_only (id : Nat) (xs : List Entry) :
    arrival (some id) xs = none ↔ ∀ e ∈ xs, id ≠ e.mailbox := by
  simp [arrival_none, eligible]

theorem log_permutation (s : Option Nat) (xs ys : List Entry) (p : xs.Perm ys) :
    arrival s xs = arrival s ys := by
  cases h : arrival s xs with
  | none => exact ((arrival_none s ys).mpr (by simpa only [← p.mem_iff] using (arrival_none s xs).mp h)).symm
  | some t => exact ((arrival_iff s ys t).mpr (by simpa only [← p.mem_iff] using (arrival_iff s xs t).mp h)).symm

theorem designation_bound (id t : Nat) (xs : List Entry) (h : arrival (some id) xs = some t) :
    ∃ u, arrival none xs = some u ∧ u ≤ t := by
  obtain ⟨e, he, _, rfl⟩ := ((arrival_iff _ _ _).mp h).1
  cases h' : arrival none xs with
  | none =>
    have := (arrival_none _ _).mp h' e he
    simp [eligible] at this
  | some u => exact ⟨u, rfl, ((arrival_iff _ _ _).mp h').2 e he rfl⟩

def receipt (s : Option Nat) (xs : List Entry) (agreed : Option Nat) : Option Nat :=
  agreed.or (arrival s xs)

theorem receipt_agreed (s : Option Nat) (xs : List Entry) (t : Nat) :
    receipt s xs (some t) = some t := by rfl

theorem receipt_unknown (s : Option Nat) (xs : List Entry) (agreed : Option Nat) :
    receipt s xs agreed = none ↔ agreed = none ∧ ∀ e ∈ xs, eligible s e = false := by
  cases agreed <;> simp [receipt, arrival_none]

/-- 第 12 条。发送与接收各调用一次，地点标识由外部统一编码。
primary 为 none 限已确定没有主营业地，存在与否待查时不调用。 -/
def place (primary habitual agreed : Option Nat) : Option Nat :=
  agreed.or (primary.or habitual)

theorem place_unknown (p h a : Option Nat) :
    place p h a = none ↔ a = none ∧ p = none ∧ h = none := by
  cases a <;> cases p <;> simp [place]

theorem place_order (p h a : Nat) :
    place (some p) (some h) (some a) = some a ∧
    place (some p) (some h) none = some p ∧ place none (some h) none = some h := by
  exact ⟨rfl, rfl, rfl⟩

open ContractFormationTiming

/-- 横向校验《民法典》第 137 条非对话意思表示。生效约定与接收约定独立提供。
known 为相对人知道或者应当知道数据电文进入其系统的核定日，仅在未指定且无生效约定时使用。
进入事实缺失或核定日倒置转复核。 -/
def declaration (s : Option Nat) (xs : List Entry) (known agreed : Option Nat) : Option Nat :=
  let entry := arrival s xs
  let checked := match entry, known with
    | some t, some k => if t ≤ k then some k else none
    | _, _ => none
  let form := if s.isSome then ExpressionForm.dataMessageDesignated else .dataMessageUndesignated
  effectiveDay form ⟨none, none, entry, entry, checked, agreed⟩

theorem designated_effect (id : Nat) (xs : List Entry) (known : Option Nat) :
    declaration (some id) xs known none = receipt (some id) xs none := by rfl

theorem undesignated_effect_iff (xs : List Entry) (known : Option Nat) (t : Nat) :
    declaration none xs known none = some t ↔ known = some t ∧
      ∃ u, receipt none xs none = some u ∧ u ≤ t := by
  cases h : arrival none xs <;> cases known <;>
    simp [declaration, receipt, h, effectiveDay, Option.or] <;> grind

theorem undesignated_review (xs : List Entry) (known : Option Nat) :
    declaration none xs known none = none ↔
      receipt none xs none = none ∨ known = none ∨
      ∃ u k, receipt none xs none = some u ∧ known = some k ∧ k < u := by
  cases h : arrival none xs <;> cases known <;>
    simp [declaration, receipt, h, effectiveDay, Option.or] <;> grind

theorem receipt_before_effect (xs : List Entry) (u k : Nat)
    (h : receipt none xs none = some u) (later : u < k) :
    declaration none xs (some k) none = some k ∧
      receipt none xs none ≠ declaration none xs (some k) none := by
  have effect := (undesignated_effect_iff xs (some k) k).mpr ⟨rfl, u, h, Nat.le_of_lt later⟩
  exact ⟨effect, by rw [h, effect]; exact fun eq => (Nat.ne_of_lt later) (Option.some.inj eq)⟩

theorem agreed_effect (s : Option Nat) (xs : List Entry) (known : Option Nat) (t : Nat) :
    declaration s xs known (some t) = some t := by
  cases s <;> rfl

private def events : List Entry := [⟨2, 9⟩, ⟨1, 4⟩, ⟨3, 7⟩]

example : receipt none events none = some 4 := by decide
example : receipt (some 2) events none = some 9 := by decide
example : receipt (some 5) events none = none := by decide
example : declaration none events (some 6) none = some 6 := by decide
example : declaration none events (some 3) none = none := by decide

end CnLaw.Semantics.DataMessage
