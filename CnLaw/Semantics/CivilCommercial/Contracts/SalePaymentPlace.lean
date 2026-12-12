import Init

/-!
# 《民法典》第627条：买卖价款支付地点的确定顺序

法源：2020年5月28日通过、2021年1月1日起施行的《中华人民共和国民法典》；
`corpus/civil_code_contracts.md` 第635行（第627条）、第209行（第510条）。
官方全文：https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html

第六百二十七条 买受人应当按照约定的地点支付价款。对支付地点没有约定或者约定不明确，依据本法第五百一十条的规定仍不能确定的，买受人应当在出卖人的营业地支付；但是，约定支付价款以交付标的物或者交付提取标的物单证为条件的，在交付标的物或者交付提取标的物单证的所在地支付。

第五百一十条 合同生效后，当事人就质量、价款或者报酬、履行地点等内容没有约定或者约定不明确的，可以协议补充；不能达成补充协议的，按照合同相关条款或者交易习惯确定。

本模块接收经外部核实、适用本版本的有效买卖合同事实。第510条的综合认定
是输入：相关条款或交易习惯路径以不能达成补充协议为前提；`exhausted`
表示所有适用的第510条路径均已核实仍不能确定，绝非尚未调查或仅未达成补充协议。
明确有效的现行约定已包含对变更、效力与先后关系的核实；互斥材料未解决时输入
`factConflict`。低优先级候选与有效约定地点不同，不因此认定事实冲突。

交货、交单条件分别指付款以交付标的物、交付提取标的物单证为条件；交单不含
任意发票或文件。两种条件同时存在且尚不能确定适用交付地时，应输入
`assessmentRequired`，不由程序任意择一。这里只选择付款地点，不判断交付已完成、
付款时间、价款数额、付款行为、债务消灭、违约责任或诉讼管辖。没有金额计算。
缺证、事实冲突和待人工认定分别保留；不新增立法缺陷定性。
-/

namespace CnLaw.Semantics.SalePaymentPlace

/-- 经外部归一并核实的地点标识符；任意自然数（包括0）都是有效编号，未知另行表示。 -/
abbrev Place := Nat

inductive ReviewReason where
  | missingEvidence
  | factConflict
  | assessmentRequired
  deriving DecidableEq, Repr

/-- 已核实的事实与三类未决原因分开，不以未决代替否定。 -/
inductive Evidence (α : Type) where
  | established (value : α)
  | unresolved (reason : ReviewReason)
  deriving DecidableEq, Repr

inductive UnspecifiedKind where
  | absent
  | unclear
  deriving DecidableEq, Repr

inductive Agreement where
  | specified (place : Place)
  | unspecified (kind : UnspecifiedKind)
  deriving DecidableEq, Repr

inductive Article510Basis where
  | supplementaryAgreement
  | relatedTermsOrUsage
  deriving DecidableEq, Repr

/-- `exhausted`须包含对补充协议、合同相关条款及交易习惯的完整核实。 -/
inductive Article510 where
  | fixed (basis : Article510Basis) (place : Place)
  | exhausted
  deriving DecidableEq, Repr

inductive PaymentCondition where
  | ordinary
  | goodsDelivery
  | documentDelivery
  deriving DecidableEq, Repr

inductive Stage where
  | agreement
  | article510
  | paymentCondition
  | sellerBusiness
  | goodsDelivery
  | documentDelivery
  deriving DecidableEq, Repr

inductive Basis where
  | agreement
  | article510 (basis : Article510Basis)
  | sellerBusiness
  | goodsDelivery
  | documentDelivery
  deriving DecidableEq, Repr

structure Facts where
  agreement : Evidence Agreement
  article510 : Evidence Article510
  paymentCondition : Evidence PaymentCondition
  sellerBusiness : Evidence Place
  goodsDelivery : Evidence Place
  documentDelivery : Evidence Place
  deriving DecidableEq, Repr

/-- 未决结果保留实际阻断的阶段与原因，不给出猜测地点。 -/
inductive Result where
  | determined (basis : Basis) (place : Place)
  | unresolved (stage : Stage) (reason : ReviewReason)
  deriving DecidableEq, Repr

def conditionBasis : PaymentCondition → Basis
  | .ordinary => .sellerBusiness
  | .goodsDelivery => .goodsDelivery
  | .documentDelivery => .documentDelivery

def conditionStage : PaymentCondition → Stage
  | .ordinary => .sellerBusiness
  | .goodsDelivery => .goodsDelivery
  | .documentDelivery => .documentDelivery

def selectedPlace (f : Facts) : PaymentCondition → Evidence Place
  | .ordinary => f.sellerBusiness
  | .goodsDelivery => f.goodsDelivery
  | .documentDelivery => f.documentDelivery

private def resolveAt (basis : Basis) (stage : Stage) : Evidence Place → Result
  | .established place => .determined basis place
  | .unresolved reason => .unresolved stage reason

private def resolveStatutory (f : Facts) : Result :=
  match f.paymentCondition with
  | .unresolved reason => .unresolved .paymentCondition reason
  | .established condition =>
      resolveAt (conditionBasis condition) (conditionStage condition) (selectedPlace f condition)

private def resolve510 (f : Facts) : Result :=
  match f.article510 with
  | .unresolved reason => .unresolved .article510 reason
  | .established (.fixed basis place) => .determined (.article510 basis) place
  | .established .exhausted => resolveStatutory f

/-- 第627条的完整优先链；当前阶段未决时不进入低优先级分支。 -/
def resolve (f : Facts) : Result :=
  match f.agreement with
  | .unresolved reason => .unresolved .agreement reason
  | .established (.specified place) => .determined .agreement place
  | .established (.unspecified _) => resolve510 f

/-- 法定后备规则的准入条件，不把事实未决当作“仍不能确定”。 -/
def statutoryReady (f : Facts) : Prop :=
  (∃ kind, f.agreement = .established (.unspecified kind)) ∧
    f.article510 = .established .exhausted

theorem agreed_place_overrides (f : Facts) (place : Place)
    (h : f.agreement = .established (.specified place)) :
    resolve f = .determined .agreement place := by
  simp [resolve, h]

theorem agreement_unresolved_blocks (f : Facts) (reason : ReviewReason)
    (h : f.agreement = .unresolved reason) :
    resolve f = .unresolved .agreement reason := by
  simp [resolve, h]

theorem article510_place_overrides (f : Facts) (kind : UnspecifiedKind)
    (basis : Article510Basis) (place : Place)
    (ha : f.agreement = .established (.unspecified kind))
    (hs : f.article510 = .established (.fixed basis place)) :
    resolve f = .determined (.article510 basis) place := by
  simp [resolve, resolve510, ha, hs]

theorem article510_unresolved_blocks (f : Facts) (kind : UnspecifiedKind)
    (reason : ReviewReason)
    (ha : f.agreement = .established (.unspecified kind))
    (hs : f.article510 = .unresolved reason) :
    resolve f = .unresolved .article510 reason := by
  simp [resolve, resolve510, ha, hs]

theorem condition_unresolved_blocks (f : Facts) (reason : ReviewReason)
    (hready : statutoryReady f) (hc : f.paymentCondition = .unresolved reason) :
    resolve f = .unresolved .paymentCondition reason := by
  obtain ⟨⟨kind, ha⟩, hs⟩ := hready
  simp [resolve, resolve510, resolveStatutory, ha, hs, hc]

/-- 三条法定路线均只读取各自对应的地点。 -/
theorem selected_place_determines (f : Facts) (condition : PaymentCondition) (place : Place)
    (hready : statutoryReady f) (hc : f.paymentCondition = .established condition)
    (hp : selectedPlace f condition = .established place) :
    resolve f = .determined (conditionBasis condition) place := by
  obtain ⟨⟨kind, ha⟩, hs⟩ := hready
  simp [resolve, resolve510, resolveStatutory, resolveAt, ha, hs, hc, hp]

/-- 任意路线、任意未决原因均保留，另外两处地点的证据不能替代本路线。 -/
theorem selected_place_unresolved (f : Facts) (condition : PaymentCondition)
    (reason : ReviewReason) (hready : statutoryReady f)
    (hc : f.paymentCondition = .established condition)
    (hp : selectedPlace f condition = .unresolved reason) :
    resolve f = .unresolved (conditionStage condition) reason := by
  obtain ⟨⟨kind, ha⟩, hs⟩ := hready
  simp [resolve, resolve510, resolveStatutory, resolveAt, ha, hs, hc, hp]

theorem goods_missing_never_falls_back (f : Facts) (reason : ReviewReason)
    (hready : statutoryReady f) (hc : f.paymentCondition = .established .goodsDelivery)
    (hp : f.goodsDelivery = .unresolved reason) :
    resolve f = .unresolved .goodsDelivery reason := by
  exact selected_place_unresolved f .goodsDelivery reason hready hc hp

theorem documents_missing_never_fall_back (f : Facts) (reason : ReviewReason)
    (hready : statutoryReady f) (hc : f.paymentCondition = .established .documentDelivery)
    (hp : f.documentDelivery = .unresolved reason) :
    resolve f = .unresolved .documentDelivery reason := by
  exact selected_place_unresolved f .documentDelivery reason hready hc hp

/-- 后备规则输出的充要条件：两级前提穷尽、条件已核实、对应地点已核实。 -/
theorem statutory_result_iff (f : Facts) (condition : PaymentCondition) (place : Place) :
    resolve f = .determined (conditionBasis condition) place ↔
      statutoryReady f ∧ f.paymentCondition = .established condition ∧
        selectedPlace f condition = .established place := by
  cases f with
  | mk agreement article510 paymentCondition seller goods documents =>
    cases condition <;>
      cases agreement with
      | unresolved reason => simp [resolve, statutoryReady, conditionBasis]
      | established agreement =>
        cases agreement with
        | specified p => simp [resolve, statutoryReady, conditionBasis]
        | unspecified kind =>
          cases article510 with
          | unresolved reason => simp [resolve, resolve510, statutoryReady, conditionBasis]
          | established article510 =>
            cases article510 with
            | fixed basis p => simp [resolve, resolve510, statutoryReady, conditionBasis]
            | exhausted =>
              cases paymentCondition with
              | unresolved reason =>
                simp [resolve, resolve510, resolveStatutory, statutoryReady, conditionBasis]
              | established c =>
                cases c <;> cases seller <;> cases goods <;> cases documents <;>
                  simp [resolve, resolve510, resolveStatutory, resolveAt, statutoryReady,
                    conditionBasis, conditionStage, selectedPlace]

/-- 即使地点编号相同，结果仍保留法律依据，三条后备路线不混同。 -/
theorem statutory_bases_distinct (first second : PaymentCondition) :
    conditionBasis first = conditionBasis second ↔ first = second := by
  cases first <;> cases second <;> decide

/-- 未决结果与任何确定地点结果不相等。 -/
theorem unresolved_is_not_determined (stage : Stage) (reason : ReviewReason)
    (basis : Basis) (place : Place) :
    Result.unresolved stage reason ≠ .determined basis place := by
  intro h
  cases h

/-- 三种未决原因保留区别，不能将冲突或待认定伪装成单纯缺证。 -/
theorem unresolved_reason_injective (stage : Stage) (first second : ReviewReason) :
    Result.unresolved stage first = .unresolved stage second ↔ first = second := by
  simp

private def witnessFacts (place : Place) : Facts :=
  { agreement := .established (.unspecified .absent)
    article510 := .established .exhausted
    paymentCondition := .established .ordinary
    sellerBusiness := .established place
    goodsDelivery := .established place
    documentDelivery := .established place }

/-- 每个地点（包括编号0）都有适用约定优先规则的可构造见证。 -/
theorem agreed_route_nonempty (place : Place) :
    ∃ f : Facts, f.agreement = .established (.specified place) ∧
      resolve f = .determined .agreement place := by
  exact ⟨{ witnessFacts place with agreement := .established (.specified place) }, rfl, rfl⟩

/-- 两种第510条路径、两种未约定状态和任意地点均有非空适用见证。 -/
theorem article510_routes_nonempty (kind : UnspecifiedKind) (basis : Article510Basis)
    (place : Place) :
    ∃ f : Facts, f.agreement = .established (.unspecified kind) ∧
      f.article510 = .established (.fixed basis place) ∧
      resolve f = .determined (.article510 basis) place := by
  exact ⟨{ witnessFacts place with
    agreement := .established (.unspecified kind)
    article510 := .established (.fixed basis place) }, rfl, rfl, rfl⟩

theorem statutory_routes_nonempty (condition : PaymentCondition) (place : Place) :
    ∃ f : Facts, statutoryReady f ∧ f.paymentCondition = .established condition ∧
      selectedPlace f condition = .established place ∧
      resolve f = .determined (conditionBasis condition) place := by
  refine ⟨{ witnessFacts place with paymentCondition := .established condition }, ?_⟩
  cases condition <;>
    simp [statutoryReady, witnessFacts, selectedPlace, resolve, resolve510,
      resolveStatutory, resolveAt, conditionBasis]

/-- 六个阻断阶段乘三种原因均可实际到达，未决规则不是矛盾前提下的空真。 -/
theorem unresolved_routes_nonempty (stage : Stage) (reason : ReviewReason) :
    ∃ f : Facts, resolve f = .unresolved stage reason := by
  cases stage with
  | agreement =>
    exact ⟨{ witnessFacts 0 with agreement := .unresolved reason }, rfl⟩
  | article510 =>
    exact ⟨{ witnessFacts 0 with article510 := .unresolved reason }, rfl⟩
  | paymentCondition =>
    exact ⟨{ witnessFacts 0 with paymentCondition := .unresolved reason }, rfl⟩
  | sellerBusiness =>
    exact ⟨{ witnessFacts 0 with sellerBusiness := .unresolved reason }, rfl⟩
  | goodsDelivery =>
    exact ⟨{ witnessFacts 0 with
      paymentCondition := .established .goodsDelivery
      goodsDelivery := .unresolved reason }, rfl⟩
  | documentDelivery =>
    exact ⟨{ witnessFacts 0 with
      paymentCondition := .established .documentDelivery
      documentDelivery := .unresolved reason }, rfl⟩

/-- 验收例地点编号：0为另一个有效地点，1甲、2乙、3出卖人营业地、4交货地、5交单地。 -/
def exampleFacts : Facts :=
  { witnessFacts 3 with
    goodsDelivery := .established 4
    documentDelivery := .established 5 }

def acceptanceCases : List (String × Facts × Result) := [
  ("约定甲地优先于510条乙地及交货地", { exampleFacts with
    agreement := .established (.specified 1)
    article510 := .established (.fixed .supplementaryAgreement 2)
    paymentCondition := .established .goodsDelivery }, .determined .agreement 1),
  ("有效约定不受下游缺证影响", { exampleFacts with
    agreement := .established (.specified 1)
    article510 := .unresolved .missingEvidence
    paymentCondition := .unresolved .assessmentRequired }, .determined .agreement 1),
  ("第510条补充协议乙地优先", { exampleFacts with
    article510 := .established (.fixed .supplementaryAgreement 2)
    paymentCondition := .established .documentDelivery },
    .determined (.article510 .supplementaryAgreement) 2),
  ("约定不明经相关条款或交易习惯确定乙地", { exampleFacts with
    agreement := .established (.unspecified .unclear)
    article510 := .established (.fixed .relatedTermsOrUsage 2) },
    .determined (.article510 .relatedTermsOrUsage) 2),
  ("两级穷尽且无交付付款条件时取营业地", exampleFacts, .determined .sellerBusiness 3),
  ("交货付款取交货地", { exampleFacts with
    paymentCondition := .established .goodsDelivery }, .determined .goodsDelivery 4),
  ("交单付款取提取标的物单证交付地", { exampleFacts with
    paymentCondition := .established .documentDelivery }, .determined .documentDelivery 5),
  ("交货地缺证不得回退营业地或交单地", { exampleFacts with
    paymentCondition := .established .goodsDelivery
    goodsDelivery := .unresolved .missingEvidence }, .unresolved .goodsDelivery .missingEvidence),
  ("交单地缺证不得回退营业地或交货地", { exampleFacts with
    paymentCondition := .established .documentDelivery
    documentDelivery := .unresolved .missingEvidence }, .unresolved .documentDelivery .missingEvidence),
  ("约定缺证不得当作无约定", { exampleFacts with
    agreement := .unresolved .missingEvidence }, .unresolved .agreement .missingEvidence),
  ("510条缺证不得当作穷尽", { exampleFacts with
    article510 := .unresolved .missingEvidence }, .unresolved .article510 .missingEvidence),
  ("付款条件缺证不得当作普通付款", { exampleFacts with
    paymentCondition := .unresolved .missingEvidence }, .unresolved .paymentCondition .missingEvidence),
  ("营业地缺证保留待核", { exampleFacts with
    sellerBusiness := .unresolved .missingEvidence }, .unresolved .sellerBusiness .missingEvidence),
  ("约定事实冲突不择一", { exampleFacts with
    agreement := .unresolved .factConflict }, .unresolved .agreement .factConflict),
  ("交货地事实冲突不回退", { exampleFacts with
    paymentCondition := .established .goodsDelivery
    goodsDelivery := .unresolved .factConflict }, .unresolved .goodsDelivery .factConflict),
  ("510条解释尚待认定不跳过", { exampleFacts with
    article510 := .unresolved .assessmentRequired }, .unresolved .article510 .assessmentRequired),
  ("组合付款条件尚待认定", { exampleFacts with
    paymentCondition := .unresolved .assessmentRequired }, .unresolved .paymentCondition .assessmentRequired),
  ("有效地点编号0不是未知", { exampleFacts with
    agreement := .established (.specified 0) }, .determined .agreement 0)
]

theorem acceptance_cases_correct :
    ∀ test ∈ acceptanceCases, resolve test.2.1 = test.2.2 := by
  decide

/-- 统一审计入口实际执行相同的验收表，任一结果不符即失败。 -/
def demo : IO Unit := do
  IO.println "《民法典》第627条支付地点：1甲、2乙、3营业地、4交货地、5交单地"
  for (label, facts, expected) in acceptanceCases do
    let actual := resolve facts
    if actual ≠ expected then
      throw (IO.userError s!"第627条验收失败：{label}；实际 {repr actual}，应为 {repr expected}")
    IO.println s!"    - {label}：{repr actual}"

end CnLaw.Semantics.SalePaymentPlace
