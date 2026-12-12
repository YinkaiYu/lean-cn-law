import CnLaw.Generated.CivilCommercial.OnlineConsumerInterp1
import CnLaw.Generated.CivilCommercial.ConsumerProtectionLaw

/-!
法释〔2022〕8号第12至14条（2022年3月15日起施行）及
消费者权益保护法第44条第1款（2013年修正，2014年3月15日起施行）。
限网络直播销售商品。消费者权益因该交易受损、证明是否充分、平台有无能力提供
指定信息均取外部认定。仅核验各项请求的特定依据，不据此认定其他请求不能成立。
-/

namespace CnLaw.Semantics.LivestreamDisclosure

theorem source_paragraphs_live :
    Generated.OnlineConsumerInterp1.sec_12.live "1" = true ∧
    Generated.OnlineConsumerInterp1.sec_12.live "2" = true ∧
    Generated.OnlineConsumerInterp1.sec_13.live "1" = true ∧
    Generated.OnlineConsumerInterp1.sec_14.live "1" = true ∧
    Generated.ConsumerProtectionLaw.sec_44.live "1" = true := by decide

/-- failed 指已经认定不能证明或不能提供，pending 指尚未作出认定。 -/
inductive Evidence where
  | established
  | failed
  | pending
  deriving DecidableEq, Repr

/-- 要求各项同时具备。任一项已确定失败时，其余待核项不影响该组结论。 -/
def together : Evidence → Evidence → Evidence
  | .failed, _ | _, .failed => .failed
  | .established, .established => .established
  | _, _ => .pending

theorem failed_iff (a b : Evidence) :
    together a b = .failed ↔ a = .failed ∨ b = .failed := by
  cases a <;> cases b <;> simp [together]

theorem established_iff (a b : Evidence) :
    together a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [together]

inductive OperatorResult where
  | outside
  | sellerLiability
  | weighFactors
  | awaitProof
  deriving DecidableEq, Repr

/-- 第12条。两项均要求证明以足以使消费者辨别的方式标明。
    双重标明后仍须综合交易外观、约定、合作模式、交易过程、消费者认知等。 -/
def operatorClaim (clicked harmed : Bool) (notSeller actualSeller : Evidence) : OperatorResult :=
  if clicked && harmed then
    match together notSeller actualSeller with
    | .failed => .sellerLiability
    | .established => .weighFactors
    | .pending => .awaitProof
  else .outside

theorem operator_iff (click harm : Bool) (a b : Evidence) :
    operatorClaim click harm a b = .sellerLiability ↔
      (click = true ∧ harm = true) ∧ (a = .failed ∨ b = .failed) := by
  rw [← failed_iff]
  unfold operatorClaim
  cases click <;> cases harm <;> cases together a b <;> simp

theorem weigh_iff (click harm : Bool) (a b : Evidence) :
    operatorClaim click harm a b = .weighFactors ↔
      (click = true ∧ harm = true) ∧ (a = .established ∧ b = .established) := by
  rw [← established_iff]
  unfold operatorClaim
  cases click <;> cases harm <;> cases together a b <;> simp

theorem proof_pending (a b : Evidence) :
    operatorClaim true true a b = .awaitProof ↔
      a ≠ .failed ∧ b ≠ .failed ∧ (a = .pending ∨ b = .pending) := by
  cases a <;> cases b <;> simp [operatorClaim, together]

/-- 第14条中特定的信息对象为直播间运营者。真实姓名或名称依主体类型选取。 -/
structure OperatorInfo where
  identity : Evidence
  address : Evidence
  effectiveContact : Evidence
  deriving Repr

def availability (i : OperatorInfo) : Evidence :=
  together i.identity (together i.address i.effectiveContact)

theorem unavailable_iff (i : OperatorInfo) :
    availability i = .failed ↔
      i.identity = .failed ∨ i.address = .failed ∨ i.effectiveContact = .failed := by
  simp only [availability, failed_iff]

theorem complete_iff (i : OperatorInfo) :
    availability i = .established ↔
      i.identity = .established ∧ i.address = .established ∧ i.effectiveContact = .established := by
  simp only [availability, established_iff]

inductive Sale where
  | selfOperated
  | hosted (info : OperatorInfo)
  deriving Repr

inductive PlatformResult where
  | sellerLiability
  | compensation
  | awaitInfo
  | noGroundHere
  deriving DecidableEq, Repr

/-- 第13条自营销售与第14条衔接消保法第44条第1款的信息不能提供责任。
    两条均不借用第12条的点击购买、双重标明要件。 -/
def platformClaim : Sale → Bool → PlatformResult
  | .selfOperated, _ => .sellerLiability
  | .hosted _, false => .noGroundHere
  | .hosted i, true => match availability i with
    | .failed => .compensation
    | .pending => .awaitInfo
    | .established => .noGroundHere

theorem self_operated (harm : Bool) :
    platformClaim .selfOperated harm = .sellerLiability := rfl

theorem compensation_iff (i : OperatorInfo) (harm : Bool) :
    platformClaim (.hosted i) harm = .compensation ↔
      harm = true ∧ (i.identity = .failed ∨ i.address = .failed ∨ i.effectiveContact = .failed) := by
  rw [← unavailable_iff]
  cases harm <;> simp only [platformClaim] <;> cases availability i <;> simp

theorem pending_info (i : OperatorInfo) (harm : Bool) :
    platformClaim (.hosted i) harm = .awaitInfo ↔
      harm = true ∧ availability i = .pending := by
  cases harm <;> simp only [platformClaim] <;> cases availability i <;> simp

inductive Recourse where
  | notYet
  | againstOperator
  | checkPaymentBasis
  deriving DecidableEq, Repr

/-- paid 表示主张平台已承担第14条责任。若与前置条件矛盾，提示核对赔付依据。 -/
def recourse (s : Sale) (harm paid : Bool) : Recourse :=
  if paid then
    if platformClaim s harm = .compensation then .againstOperator else .checkPaymentBasis
  else .notYet

theorem recourse_iff (s : Sale) (harm paid : Bool) :
    recourse s harm paid = .againstOperator ↔
      paid = true ∧ platformClaim s harm = .compensation := by
  cases paid <;> simp [recourse]

theorem hosted_recourse_iff (i : OperatorInfo) (harm paid : Bool) :
    recourse (.hosted i) harm paid = .againstOperator ↔
      paid = true ∧ harm = true ∧
      (i.identity = .failed ∨ i.address = .failed ∨ i.effectiveContact = .failed) := by
  rw [recourse_iff, compensation_iff]

theorem inconsistent_payment (s : Sale) (harm : Bool)
    (h : platformClaim s harm ≠ .compensation) :
    recourse s harm true = .checkPaymentBasis := by simp [recourse, h]

theorem contact_example :
    let s := Sale.hosted ⟨.established, .established, .failed⟩
    operatorClaim true true .established .failed = .sellerLiability ∧
    operatorClaim true true .established .established = .weighFactors ∧
    operatorClaim false true .established .failed = .outside ∧
    platformClaim s true = .compensation ∧
    recourse s true false = .notYet ∧ recourse s true true = .againstOperator := by decide

def demoOutput : IO Unit := do
  let s := Sale.hosted ⟨.established, .established, .failed⟩
  IO.println s!"网络直播销售（第12至14条）未能证明标明实际销售者 {repr (operatorClaim true true .established .failed)}，平台不能提供有效联系方式 {repr (platformClaim s true)}，赔偿后 {repr (recourse s true true)}"

end CnLaw.Semantics.LivestreamDisclosure
