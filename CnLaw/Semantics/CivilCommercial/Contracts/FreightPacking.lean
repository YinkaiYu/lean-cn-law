import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part004
import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part002

/-! 《民法典》第825—827条及第619条转介第510条。
限普通货运，事实及包装标准由外部核定。
不处理第828条危险物品特别规则。 -/
namespace CnLaw.Semantics.FreightPacking

open CnLaw.Generated.CivilCodeContracts in
theorem articles_live :
    sec_825.live "" = true ∧
    sec_826.live "" = true ∧
    sec_827.live "" = true ∧
    sec_619.live "" = true := by
  decide

/-- 已确认是、否，或事实待核。 -/
inductive Fact where
  | yes | no | pending
  deriving DecidableEq, Repr

def both : Fact → Fact → Fact
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .pending

def either : Fact → Fact → Fact
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .pending

inductive Duty where
  | fulfilled | violated | pending | notApplicable
  deriving DecidableEq, Repr

def duty : Fact → Duty
  | .yes => .fulfilled
  | .no => .violated
  | .pending => .pending

/-- 第825条第一款。收货人字段包含凭指示确定的收货人；
other 包含其他必要运输情况。各字段表示准确且完整。 -/
structure Declaration where
  consignee : Fact
  goodsName : Fact
  nature : Fact
  weight : Fact
  quantity : Fact
  destination : Fact
  other : Fact
  deriving DecidableEq, Repr

def declaration825 (d : Declaration) : Duty :=
  duty (both d.consignee
    (both d.goodsName
      (both d.nature
        (both d.weight
          (both d.quantity
            (both d.destination d.other))))))

theorem declaration_fulfilled_iff (d : Declaration) :
    declaration825 d = .fulfilled ↔
      d.consignee = .yes ∧ d.goodsName = .yes ∧
      d.nature = .yes ∧ d.weight = .yes ∧
      d.quantity = .yes ∧ d.destination = .yes ∧
      d.other = .yes := by
  have hb (a b : Fact) :
      both a b = .yes ↔ a = .yes ∧ b = .yes := by
    cases a <;> cases b <;> decide
  have hd (a : Fact) :
      duty a = .fulfilled ↔ a = .yes := by
    cases a <;> decide
  simp only [declaration825, hd, hb]

theorem consignee_violation (d : Declaration)
    (h : d.consignee = .no) :
    declaration825 d = .violated := by
  simp [declaration825, h, both, duty]

/-- 第825条第二款。赔偿责任成立与金额计算分离。
不成立仅表示本款依据不成立。 -/
inductive Compensation where
  | liable | noBasis | pending
  deriving DecidableEq, Repr

/-- falseReport：申报不实；importantOmission：重要遗漏；
causedLoss：上述行为造成承运人损失的因果事实。
不将一般申报义务违反自动等同于赔偿责任。 -/
def compensation825 (falseReport importantOmission
    causedLoss : Fact) : Compensation :=
  match both (either falseReport importantOmission) causedLoss with
  | .yes => .liable
  | .no => .noBasis
  | .pending => .pending

theorem compensation_iff (f o c : Fact) :
    compensation825 f o c = .liable ↔
      (f = .yes ∨ o = .yes) ∧ c = .yes := by
  cases f <;> cases o <;> cases c <;> decide

theorem no_causal_loss (f o : Fact) :
    compensation825 f o .no = .noBasis := by
  cases f <;> cases o <;> rfl

theorem no_reporting_ground (c : Fact) :
    compensation825 .no .no c = .noBasis := rfl

theorem causal_loss_pending (f o : Fact)
    (h : f = .yes ∨ o = .yes) :
    compensation825 f o .pending = .pending := by
  rcases h with h | h
  · subst f
    rfl
  · subst o
    cases f <;> rfl

/-- 第826条。submitted 指已向承运人提交办理完毕的
全部必要手续文件，不是仅提出申请或仅办完手续。 -/
def documents826 (required completed submitted : Fact) : Duty :=
  match required with
  | .no => .notApplicable
  | .pending => .pending
  | .yes => duty (both completed submitted)

theorem documents_not_required (c s : Fact) :
    documents826 .no c s = .notApplicable := rfl

theorem documents_requirement_pending (c s : Fact) :
    documents826 .pending c s = .pending := rfl

theorem documents_fulfilled_iff (r c s : Fact) :
    documents826 r c s = .fulfilled ↔
      r = .yes ∧ c = .yes ∧ s = .yes := by
  cases r <;> cases c <;> cases s <;> decide

theorem documents_violation_iff (r c s : Fact) :
    documents826 r c s = .violated ↔
      r = .yes ∧ (c = .no ∨ s = .no) := by
  cases r <;> cases c <;> cases s <;> decide

/-- 包装方式是否已经确定。
unresolved 指确认无约定、约定不明确或该层仍不能确定；
pending 指是否确定尚待核，不得径直进入下一层。 -/
inductive Determination where
  | determined | unresolved | pending
  deriving DecidableEq, Repr

inductive PackingBasis where
  | agreed
  | supplemented
  | generalMethod
  | protectiveEco
  | pending
  deriving DecidableEq, Repr

/-- 第827条第一款 → 第619条 → 第510条。
supplement 指依第510条完成补充协议，或在不能达成
补充协议时依合同相关条款、交易习惯确定的结果。
general 指是否存在通用包装方式。 -/
def packingBasis (agreement supplement : Determination)
    (general : Fact) : PackingBasis :=
  match agreement with
  | .determined => .agreed
  | .pending => .pending
  | .unresolved =>
    match supplement with
    | .determined => .supplemented
    | .pending => .pending
    | .unresolved =>
      match general with
      | .yes => .generalMethod
      | .no => .protectiveEco
      | .pending => .pending

theorem agreed_priority (s : Determination) (g : Fact) :
    packingBasis .determined s g = .agreed := rfl

theorem supplemented_iff (a s : Determination) (g : Fact) :
    packingBasis a s g = .supplemented ↔
      a = .unresolved ∧ s = .determined := by
  cases a <;> cases s <;> cases g <;> decide

theorem general_method_iff (a s : Determination) (g : Fact) :
    packingBasis a s g = .generalMethod ↔
      a = .unresolved ∧ s = .unresolved ∧ g = .yes := by
  cases a <;> cases s <;> cases g <;> decide

theorem protective_eco_iff (a s : Determination) (g : Fact) :
    packingBasis a s g = .protectiveEco ↔
      a = .unresolved ∧ s = .unresolved ∧ g = .no := by
  cases a <;> cases s <;> cases g <;> decide

theorem basis_pending_iff (a s : Determination) (g : Fact) :
    packingBasis a s g = .pending ↔
      a = .pending ∨
      (a = .unresolved ∧ s = .pending) ∨
      (a = .unresolved ∧ s = .unresolved ∧ g = .pending) := by
  cases a <;> cases s <;> cases g <;> decide

/-- 各字段是对相应标准的独立符合性认定。
protects：足以保护货物；saves：有利于节约资源；
ecology：有利于保护生态环境。 -/
structure PackingFacts where
  agrees : Fact
  supplements : Fact
  general : Fact
  protects : Fact
  saves : Fact
  ecology : Fact
  deriving DecidableEq, Repr

def packingDuty (b : PackingBasis) (p : PackingFacts) : Duty :=
  match b with
  | .agreed => duty p.agrees
  | .supplemented => duty p.supplements
  | .generalMethod => duty p.general
  | .protectiveEco =>
    duty (both p.protects (both p.saves p.ecology))
  | .pending => .pending

theorem agreed_compliance (p : PackingFacts) :
    packingDuty .agreed p = duty p.agrees := rfl

theorem supplemented_compliance (p : PackingFacts) :
    packingDuty .supplemented p = duty p.supplements := rfl

theorem general_compliance (p : PackingFacts) :
    packingDuty .generalMethod p = duty p.general := rfl

theorem eco_fulfilled_iff (p : PackingFacts) :
    packingDuty .protectiveEco p = .fulfilled ↔
      p.protects = .yes ∧ p.saves = .yes ∧
      p.ecology = .yes := by
  rcases p with ⟨a, s, g, x, y, z⟩
  simp only [packingDuty]
  cases x <;> cases y <;> cases z <;> decide

theorem eco_violation_iff (p : PackingFacts) :
    packingDuty .protectiveEco p = .violated ↔
      p.protects = .no ∨ p.saves = .no ∨
      p.ecology = .no := by
  rcases p with ⟨a, s, g, x, y, z⟩
  simp only [packingDuty]
  cases x <;> cases y <;> cases z <;> decide

/-- 第827条第二款仅授予拒运权限，不产生拒运义务。
noBasis 不排除其他法律依据。 -/
inductive Refusal where
  | mayRefuse | noBasis | pending
  deriving DecidableEq, Repr

def refusal827 : Duty → Refusal
  | .violated => .mayRefuse
  | .pending => .pending
  | _ => .noBasis

def packing827 (a s : Determination) (g : Fact)
    (p : PackingFacts) : Duty × Refusal :=
  let d := packingDuty (packingBasis a s g) p
  (d, refusal827 d)

theorem refusal_iff (d : Duty) :
    refusal827 d = .mayRefuse ↔ d = .violated := by
  cases d <;> decide

theorem packing_refusal_iff (a s : Determination)
    (g : Fact) (p : PackingFacts) :
    (packing827 a s g p).2 = .mayRefuse ↔
      packingDuty (packingBasis a s g) p = .violated := by
  exact refusal_iff (packingDuty (packingBasis a s g) p)

theorem pending_basis_no_refusal (a s : Determination)
    (g : Fact) (p : PackingFacts)
    (h : packingBasis a s g = .pending) :
    packing827 a s g p = (.pending, .pending) := by
  simp [packing827, h, packingDuty, refusal827]

theorem no_agreement_general_ok (p : PackingFacts)
    (h : p.general = .yes) :
    packing827 .unresolved .unresolved .yes p =
      (.fulfilled, .noBasis) := by
  simp [packing827, packingBasis, packingDuty,
    h, duty, refusal827]

theorem no_agreement_eco_ok (p : PackingFacts)
    (h : p.protects = .yes ∧ p.saves = .yes ∧
      p.ecology = .yes) :
    packing827 .unresolved .unresolved .no p =
      (.fulfilled, .noBasis) := by
  have hd := (eco_fulfilled_iff p).2 h
  simp [packing827, packingBasis, hd, refusal827]

/-- 专题入口。三个条文分别输出，不相互替代。 -/
def assess (d : Declaration) (f o c : Fact)
    (required completed submitted : Fact)
    (a s : Determination) (g : Fact) (p : PackingFacts) :=
  (declaration825 d, compensation825 f o c,
    documents826 required completed submitted,
    packing827 a s g p)

private def accurate : Declaration :=
  ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes⟩

private def packed : PackingFacts :=
  ⟨.yes, .yes, .yes, .yes, .yes, .yes⟩

example : declaration825 accurate = .fulfilled := by decide
example : declaration825 { accurate with weight := .no } =
    .violated := by decide
example : declaration825 { accurate with other := .pending } =
    .pending := by decide

example : compensation825 .yes .no .yes = .liable := by decide
example : compensation825 .no .yes .yes = .liable := by decide
example : compensation825 .yes .yes .no = .noBasis := by decide
example : compensation825 .no .no .yes = .noBasis := by decide
example : compensation825 .pending .no .yes = .pending := by decide

example : documents826 .yes .yes .yes = .fulfilled := by decide
example : documents826 .yes .yes .no = .violated := by decide
example : documents826 .yes .no .yes = .violated := by decide
example : documents826 .no .no .no = .notApplicable := by decide
example : documents826 .yes .yes .pending = .pending := by decide

example : packing827 .determined .unresolved .yes
    { packed with agrees := .no } =
    (.violated, .mayRefuse) := by decide

example : packing827 .unresolved .determined .yes
    { packed with supplements := .no } =
    (.violated, .mayRefuse) := by decide

example : packing827 .unresolved .unresolved .yes packed =
    (.fulfilled, .noBasis) := by decide

example : packing827 .unresolved .unresolved .no packed =
    (.fulfilled, .noBasis) := by decide

example : packing827 .unresolved .unresolved .no
    { packed with protects := .no } =
    (.violated, .mayRefuse) := by decide

example : packing827 .unresolved .unresolved .no
    { packed with saves := .no } =
    (.violated, .mayRefuse) := by decide

example : packing827 .unresolved .unresolved .no
    { packed with ecology := .no } =
    (.violated, .mayRefuse) := by decide

example : packing827 .unresolved .unresolved .no
    { packed with ecology := .pending } =
    (.pending, .pending) := by decide

example : packing827 .unresolved .pending .yes packed =
    (.pending, .pending) := by decide

example : packing827 .unresolved .unresolved .pending packed =
    (.pending, .pending) := by decide

def demoOutput : IO Unit := do
  IO.println s!"无包装约定，通用包装合规：{repr (packing827 .unresolved .unresolved .yes packed)}"
  IO.println s!"无通用方式，包装不利于生态保护：{repr (packing827 .unresolved .unresolved .no { packed with ecology := .no })}"
  IO.println s!"申报不实致承运人损失：{repr (compensation825 .yes .no .yes)}"

end CnLaw.Semantics.FreightPacking
