import Std

/-! 《中华人民共和国增值税法》第十条第四、五项（2026-01-01 起），
实施条例第八条普通实际出口、第九条第一、二项。仅作税率分类。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html

Separate policy screen: 财政部 税务总局公告2026年第11号第一、六、七条。
https://fgk.chinatax.gov.cn/zcfgk/c102416/c5247437/content.html
No decision on refund, exemption, collection, filing, tax amount or alternative rates. -/
namespace CnLaw.Semantics.VatStatutoryZeroRate

/-- Regulation Art. 9(1); externally classified, including outsourcing scope. -/
inductive Service
  | researchAndDevelopment | energyPerformanceContracting | design
  | radioFilmTvProductionAndDistribution | software | circuitDesignAndTesting
  | informationSystems | businessProcessManagement | offshoreOutsourcing
  deriving DecidableEq

inductive Buyer | overseasEntity | overseasIndividual | domestic deriving DecidableEq

/-- Evidence concerns one transaction. Unknown or other services cannot be reclassified
as technology. Deemed exports and Regulation Art. 9(3) are outside this slice. -/
inductive Supply
  | ordinaryGoods (declared departed noStateCouncilException : Option Bool)
  | listedService (kind : Service) (consumedEntirelyAbroad : Option Bool)
  | technologyTransfer (usedEntirelyAbroad : Option Bool)
  | outsideOrUnknown
  deriving DecidableEq

structure Case where
  year : Nat
  statuteVersionConfirmed : Option Bool
  domesticTaxpayer : Option Bool
  crossBorderSale : Option Bool
  buyer : Option Buyer
  supply : Supply

inductive Basis | goods | service | technology deriving DecidableEq

def Common (c : Case) : Prop :=
  2026 ≤ c.year ∧ c.statuteVersionConfirmed = some true ∧
  c.domesticTaxpayer = some true ∧ c.crossBorderSale = some true

instance (c : Case) : Decidable (Common c) := by unfold Common; infer_instance

/-- Statutory candidate only. Never use alone as a policy determination. -/
def candidate? (c : Case) : Option Basis :=
  if Common c then
    match c.supply, c.buyer with
    | .ordinaryGoods (some true) (some true) (some true), some .overseasEntity
    | .ordinaryGoods (some true) (some true) (some true), some .overseasIndividual => some .goods
    | .listedService _ (some true), some .overseasEntity => some .service
    | .technologyTransfer (some true), some .overseasEntity => some .technology
    | _, _ => none
  else none

/-- Independently checked for this transaction and its effective date. Only the
ordinary route under Announcement 11 is supported. External review must exclude
Arts. VI/VII, waivers and any product-, period- or taxpayer-specific conflicts. -/
structure Policy where
  announcement11VersionConfirmed : Option Bool
  noConflictingTreatment : Option Bool
  actualServiceRecipientAbroad : Option Bool
  unrelatedToDomesticGoodsRealtyAndNaturalResources : Option Bool

def Compatible (p : Policy) (b : Basis) : Prop :=
  p.announcement11VersionConfirmed = some true ∧ p.noConflictingTreatment = some true ∧
  match b with
  | .goods => True
  | .service => p.actualServiceRecipientAbroad = some true ∧
      p.unrelatedToDomesticGoodsRealtyAndNaturalResources = some true
  | .technology => p.unrelatedToDomesticGoodsRealtyAndNaturalResources = some true

instance (p : Policy) (b : Basis) : Decidable (Compatible p b) := by
  cases b <;> unfold Compatible <;> simp only <;> infer_instance

/-- A positive zero-rate classification tagged with legal basis; none means
no conclusion. Not a refund rate, proof of entitlement or a zero payment. -/
def zeroRate? (c : Case) (p : Policy) : Option Basis :=
  match candidate? c with
  | none => none
  | some b => if Compatible p b then some b else none

theorem outside (c : Case) (h : ¬ Common c) : candidate? c = none := by
  simp [candidate?, h]

theorem goods_iff (c : Case) (a d e : Option Bool) (h : c.supply = .ordinaryGoods a d e) :
    candidate? c = some .goods ↔ Common c ∧ a = some true ∧ d = some true ∧
    e = some true ∧ (c.buyer = some .overseasEntity ∨ c.buyer = some .overseasIndividual) := by
  by_cases hc : Common c
  · cases a <;> cases d <;> cases e <;> simp [candidate?, hc, h]
    rename_i x y z
    cases x <;> cases y <;> cases z <;> simp
    cases hb : c.buyer with
    | none => simp
    | some b => cases b <;> simp
  · simp [outside c hc, hc]

theorem service_iff (c : Case) (k : Service) (a : Option Bool)
    (h : c.supply = .listedService k a) :
    candidate? c = some .service ↔ Common c ∧ c.buyer = some .overseasEntity ∧
    a = some true := by
  cases hb : c.buyer with
  | none => cases a <;> simp [candidate?, h, hb] <;> rename_i x <;> cases x <;> simp
  | some b =>
    cases a with
    | none => simp [candidate?, h, hb]
    | some x => cases b <;> cases x <;> simp [candidate?, h, hb]

theorem technology_iff (c : Case) (a : Option Bool) (h : c.supply = .technologyTransfer a) :
    candidate? c = some .technology ↔ Common c ∧ c.buyer = some .overseasEntity ∧
    a = some true := by
  cases a with
  | none => simp [candidate?, h]
  | some x =>
    cases hb : c.buyer with
    | none => cases x <;> simp [candidate?, h, hb]
    | some b => cases b <;> cases x <;> simp [candidate?, h, hb]

theorem zero_iff (c : Case) (p : Policy) (b : Basis) :
    zeroRate? c p = some b ↔ candidate? c = some b ∧ Compatible p b := by
  cases h : candidate? c with
  | none => simp [zeroRate?, h]
  | some k =>
    by_cases he : k = b
    · subst k; simp [zeroRate?, h]
    · simp [zeroRate?, h, he]

theorem refusal_iff (c : Case) (p : Policy) :
    zeroRate? c p = none ↔ ∀ b, candidate? c = some b → ¬ Compatible p b := by
  cases h : candidate? c <;> simp [zeroRate?, h]

theorem policy_required (c : Case) (p : Policy)
    (h : p.announcement11VersionConfirmed ≠ some true ∨ p.noConflictingTreatment ≠ some true) :
    zeroRate? c p = none := by
  apply (refusal_iff c p).mpr
  intro b _ hb
  exact h.elim (fun hn => hn hb.1) (fun hn => hn hb.2.1)

theorem unsupported (c : Case) (h : c.supply = .outsideOrUnknown) :
    candidate? c = none := by simp [candidate?, h]

theorem statutory_evidence_required (c : Case) (p : Policy) (h : ¬ Common c) :
    zeroRate? c p = none := by simp [zeroRate?, outside c h]

private def clean : Policy := ⟨some true, some true, some true, some true⟩
private def sale (s : Supply) (b : Buyer := .overseasEntity) : Case :=
  ⟨2026, some true, some true, some true, some b, s⟩
private def goods := Supply.ordinaryGoods (some true) (some true) (some true)
private def software := Supply.listedService .software (some true)
private def tech := Supply.technologyTransfer (some true)

example : zeroRate? (sale goods .overseasIndividual) clean = some .goods := by decide
example : zeroRate? (sale goods .domestic) clean = none := by decide
example : zeroRate? (sale (.ordinaryGoods (some true) (some false) (some true))) clean =
    none := by decide
example : zeroRate? (sale (.ordinaryGoods (some true) (some true) none)) clean = none := by decide
example : zeroRate? (sale software) clean = some .service := by decide
example : zeroRate? (sale software .overseasIndividual) clean = none := by decide
example : zeroRate? (sale software) {clean with actualServiceRecipientAbroad := none} =
    none := by decide
example : zeroRate? (sale tech) {clean with actualServiceRecipientAbroad := none} =
    some .technology := by decide
example : zeroRate? (sale tech) {clean with unrelatedToDomesticGoodsRealtyAndNaturalResources := some false} = none := by decide
example : zeroRate? (sale goods) {clean with noConflictingTreatment := some false} =
    none := by decide
example : zeroRate? (sale .outsideOrUnknown) clean = none := by decide
example : zeroRate? {sale goods with year := 2025} clean = none := by decide

end CnLaw.Semantics.VatStatutoryZeroRate
