import CnLaw.Generated.CivilCommercial.CivilCodeSuccession

/-!
# 民法典第1125条：继承权与受遗赠权丧失

独立补充 Basic.lean 的单事由模型，不改变既有继承分配引擎。
假设现行规则适用及主体身份已经外部确定。

第一款第一、二项为绝对丧失事由；第三至五项分别核查第二款例外。
第三款不适用第二款例外。
事实未明不等于事实不存在，已确定的独立丧失事由不受其他缺证影响。

继承编解释（一）第5至9条用于外部事实认定：
第5条涉及法院裁判确认；第6条涉及严重虐待认定及刑事责任独立性；
第7条明确继承人故意杀害被继承人包括既遂和未遂；
第8条涉及绝对事由与遗嘱指定；
第9条规定第四项情节严重的一种充分情形。
不在本模块判定遗嘱效力、个案裁量、时间效力或遗产份额。
-/

namespace CnLaw.Semantics.Succession.Disqualification

def article1125 := CnLaw.Generated.CivilCodeSuccession.sec_1125

/-- 已确认存在、已确认不存在、尚不能确认。 -/
inductive Fact where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

/-- 按待判断的权利确定主体身份。 -/
inductive Claimant where
  | heir
  | legatee
  deriving DecidableEq, Repr

def either : Fact → Fact → Fact
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

def both : Fact → Fact → Fact
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def negate : Fact → Fact
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

private theorem either_yes_iff (a b : Fact) :
    either a b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

private theorem either_no_iff (a b : Fact) :
    either a b = .no ↔ a = .no ∧ b = .no := by
  cases a <;> cases b <;> decide

private theorem both_yes_iff (a b : Fact) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

private theorem both_no_iff (a b : Fact) :
    both a b = .no ↔ a = .no ∨ b = .no := by
  cases a <;> cases b <;> decide

private theorem negate_yes_iff (a : Fact) :
    negate a = .yes ↔ a = .no := by
  cases a <;> decide

private theorem negate_no_iff (a : Fact) :
    negate a = .no ↔ a = .yes := by
  cases a <;> decide

/--
第三至五项分别使用独立记录。
conduct 表示相应完整法定事由是否成立。
三个例外事实均针对本项行为，不得借用其他事由的宽恕。
同一项存在多次行为时，例外事实须覆盖本项相关行为。
-/
structure RelativeGround where
  conduct : Fact
  repented : Fact
  forgiven : Fact
  namedLaterAsHeir : Fact
  deriving DecidableEq, Repr

/-- 五项完整法定事由分别输入，不以单一事由替代并存事实。 -/
structure Case where
  -- 第一项：故意杀害被继承人；继承人的既遂、未遂均包括。
  intentionalKilling : Fact
  -- 第二项：为争夺遗产而杀害其他继承人。
  estateRivalKilling : Fact
  -- 第三项：遗弃被继承人，或者虐待被继承人情节严重。
  abandonmentOrSevereAbuse : RelativeGround
  -- 第四项：伪造、篡改、隐匿或者销毁遗嘱，情节严重。
  seriousWillTampering : RelativeGround
  -- 第五项：以欺诈、胁迫迫使或妨碍立、改、撤遗嘱，情节严重。
  seriousWillInterference : RelativeGround
  deriving DecidableEq, Repr

/-- 第1125条第二款：悔改且（宽恕或者事后遗嘱列为继承人）。 -/
def exceptionStatus (g : RelativeGround) : Fact :=
  both g.repented (either g.forgiven g.namedLaterAsHeir)

/--
单项丧失权利的判断。
yes：该项构成丧失事由；no：该项不构成丧失事由；
unknown：该项是否导致丧失仍待核。
受遗赠人不适用第二款例外。
-/
def relativeLoss : Claimant → RelativeGround → Fact
  | .heir, g => both g.conduct (negate (exceptionStatus g))
  | .legatee, g => g.conduct

/--
综合判断第1125条三款。
yes：丧失相应权利。
no：不因本条丧失相应权利。
unknown：依据已输入事实尚不能确定是否丧失。
不因本条丧失不等于已经取得遗产或确认遗嘱有效。
-/
def loss1125 (role : Claimant) (c : Case) : Fact :=
  either c.intentionalKilling
    (either c.estateRivalKilling
      (either (relativeLoss role c.abandonmentOrSevereAbuse)
        (either (relativeLoss role c.seriousWillTampering)
          (relativeLoss role c.seriousWillInterference))))

/-- 第二款例外成立的充分必要条件。 -/
theorem exception_yes_iff (g : RelativeGround) :
    exceptionStatus g = .yes ↔
      g.repented = .yes ∧
        (g.forgiven = .yes ∨ g.namedLaterAsHeir = .yes) := by
  simp only [exceptionStatus, both_yes_iff, either_yes_iff]

/-- 第二款例外确定不成立的充分必要条件。 -/
theorem exception_no_iff (g : RelativeGround) :
    exceptionStatus g = .no ↔
      g.repented = .no ∨
        (g.forgiven = .no ∧ g.namedLaterAsHeir = .no) := by
  simp only [exceptionStatus, both_no_iff, either_no_iff]

/-- 继承人的第三至五项：行为成立且例外确定不成立，方确定该项导致丧失。 -/
theorem heir_ground_lost_iff (g : RelativeGround) :
    relativeLoss .heir g = .yes ↔
      g.conduct = .yes ∧ exceptionStatus g = .no := by
  simp only [relativeLoss, both_yes_iff, negate_yes_iff]

/-- 行为确定不存在或本项例外确定成立，均可排除该项丧失。 -/
theorem heir_ground_clear_iff (g : RelativeGround) :
    relativeLoss .heir g = .no ↔
      g.conduct = .no ∨ exceptionStatus g = .yes := by
  simp only [relativeLoss, both_no_iff, negate_no_iff]

/-- 单项既不能确定导致丧失，也不能确定排除丧失时，保留待核。 -/
theorem heir_ground_pending_iff (g : RelativeGround) :
    relativeLoss .heir g = .unknown ↔
      ¬ (g.conduct = .yes ∧ exceptionStatus g = .no) ∧
      ¬ (g.conduct = .no ∨ exceptionStatus g = .yes) := by
  rw [← heir_ground_lost_iff g, ← heir_ground_clear_iff g]
  cases relativeLoss .heir g <;> decide

/-- 第三款：受遗赠人的单项结论完全不受第二款例外事实影响。 -/
theorem legatee_ground_unchanged (g : RelativeGround) :
    relativeLoss .legatee g = g.conduct := by
  rfl

/-- 五项中至少一项确定导致丧失，当且仅当综合结论为丧失。 -/
theorem loss_yes_iff (role : Claimant) (c : Case) :
    loss1125 role c = .yes ↔
      c.intentionalKilling = .yes ∨
      c.estateRivalKilling = .yes ∨
      relativeLoss role c.abandonmentOrSevereAbuse = .yes ∨
      relativeLoss role c.seriousWillTampering = .yes ∨
      relativeLoss role c.seriousWillInterference = .yes := by
  simp only [loss1125, either_yes_iff]

/-- 五项均确定不导致丧失，当且仅当综合结论为不因本条丧失。 -/
theorem loss_no_iff (role : Claimant) (c : Case) :
    loss1125 role c = .no ↔
      c.intentionalKilling = .no ∧
      c.estateRivalKilling = .no ∧
      relativeLoss role c.abandonmentOrSevereAbuse = .no ∧
      relativeLoss role c.seriousWillTampering = .no ∧
      relativeLoss role c.seriousWillInterference = .no := by
  simp only [loss1125, either_no_iff]

/-- 无已确定的丧失事由且尚未排除全部事由时，综合结论待核。 -/
theorem loss_pending_iff (role : Claimant) (c : Case) :
    loss1125 role c = .unknown ↔
      ¬ (c.intentionalKilling = .yes ∨
         c.estateRivalKilling = .yes ∨
         relativeLoss role c.abandonmentOrSevereAbuse = .yes ∨
         relativeLoss role c.seriousWillTampering = .yes ∨
         relativeLoss role c.seriousWillInterference = .yes) ∧
      ¬ (c.intentionalKilling = .no ∧
         c.estateRivalKilling = .no ∧
         relativeLoss role c.abandonmentOrSevereAbuse = .no ∧
         relativeLoss role c.seriousWillTampering = .no ∧
         relativeLoss role c.seriousWillInterference = .no) := by
  rw [← loss_yes_iff role c, ← loss_no_iff role c]
  cases loss1125 role c <;> decide

/-- 任一绝对事由成立，其他事由及宽恕事实均不能阻却丧失。 -/
theorem absolute_priority (role : Claimant) (c : Case)
    (h : c.intentionalKilling = .yes ∨
         c.estateRivalKilling = .yes) :
    loss1125 role c = .yes := by
  apply (loss_yes_iff role c).2
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- 继承人五项事由的综合丧失条件，第三至五项分别核查例外。 -/
theorem heir_loss_iff (c : Case) :
    loss1125 .heir c = .yes ↔
      c.intentionalKilling = .yes ∨
      c.estateRivalKilling = .yes ∨
      (c.abandonmentOrSevereAbuse.conduct = .yes ∧
        exceptionStatus c.abandonmentOrSevereAbuse = .no) ∨
      (c.seriousWillTampering.conduct = .yes ∧
        exceptionStatus c.seriousWillTampering = .no) ∨
      (c.seriousWillInterference.conduct = .yes ∧
        exceptionStatus c.seriousWillInterference = .no) := by
  simp only [loss_yes_iff, heir_ground_lost_iff]

/-- 受遗赠人任一法定事由成立，即确定丧失受遗赠权。 -/
theorem legatee_loss_iff (c : Case) :
    loss1125 .legatee c = .yes ↔
      c.intentionalKilling = .yes ∨
      c.estateRivalKilling = .yes ∨
      c.abandonmentOrSevereAbuse.conduct = .yes ∨
      c.seriousWillTampering.conduct = .yes ∨
      c.seriousWillInterference.conduct = .yes := by
  simp only [loss_yes_iff, legatee_ground_unchanged]

/-! ## 可执行边界算例 -/

private def absent : RelativeGround :=
  ⟨.no, .unknown, .unknown, .unknown⟩

private def forgivenGround : RelativeGround :=
  ⟨.yes, .yes, .yes, .no⟩

private def laterNamedGround : RelativeGround :=
  ⟨.yes, .yes, .no, .yes⟩

private def unrepentedGround : RelativeGround :=
  ⟨.yes, .no, .yes, .yes⟩

private def pendingRepentance : RelativeGround :=
  ⟨.yes, .unknown, .yes, .no⟩

private def unknownConduct : RelativeGround :=
  ⟨.unknown, .no, .yes, .yes⟩

-- 两项行为并存，分别满足不同例外路径。
example :
    loss1125 .heir
      ⟨.no, .no, forgivenGround, laterNamedGround, absent⟩ = .no := by
  decide

-- 第三项获宽恕不能替代第四项的悔改。
example :
    loss1125 .heir
      ⟨.no, .no, forgivenGround, unrepentedGround, absent⟩ = .yes := by
  decide

-- 一项例外成立，另一项悔改待核，不能推定保留继承权。
example :
    loss1125 .heir
      ⟨.no, .no, forgivenGround, pendingRepentance, absent⟩ = .unknown := by
  decide

-- 第一项绝对事由成立，其他例外和缺证均不能改变结论。
example :
    loss1125 .heir
      ⟨.yes, .unknown, forgivenGround, laterNamedGround, pendingRepentance⟩
      = .yes := by
  decide

-- 第二项绝对事由成立，第一项缺证不影响结论。
example :
    loss1125 .heir
      ⟨.unknown, .yes, absent, absent, absent⟩ = .yes := by
  decide

-- 相同事实仅改变主体身份，受遗赠人仍丧失受遗赠权。
example :
    loss1125 .legatee
      ⟨.no, .no, forgivenGround, laterNamedGround, absent⟩ = .yes := by
  decide

-- 第五项行为待核，不能视为未实施行为。
example :
    loss1125 .heir
      ⟨.no, .no, absent, absent, unknownConduct⟩ = .unknown := by
  decide

-- 第一项待核，其余事由均排除。
example :
    loss1125 .heir
      ⟨.unknown, .no, absent, absent, absent⟩ = .unknown := by
  decide

-- 全部行为确定不存在，无须核查无关例外事实。
example :
    loss1125 .heir
      ⟨.no, .no, absent, absent, absent⟩ = .no := by
  decide

example :
    loss1125 .legatee
      ⟨.no, .no, absent, absent, absent⟩ = .no := by
  decide

-- 事后遗嘱列名成立，宽恕事实缺证不妨碍例外成立。
example :
    exceptionStatus ⟨.yes, .yes, .unknown, .yes⟩ = .yes := by
  decide

-- 宽恕和事后列名均成立，仍不能替代悔改。
example :
    exceptionStatus unrepentedGround = .no := by
  decide

-- 仅有悔改，两种意思表示均确定不存在，例外不成立。
example :
    exceptionStatus ⟨.yes, .yes, .no, .no⟩ = .no := by
  decide

-- 缺少两种意思表示之一的证据，不能推定例外不成立。
example :
    exceptionStatus ⟨.yes, .yes, .no, .unknown⟩ = .unknown := by
  decide

-- 第五项独立成立足以导致继承权丧失。
example :
    loss1125 .heir
      ⟨.no, .no, absent, absent, unrepentedGround⟩ = .yes := by
  decide

end CnLaw.Semantics.Succession.Disqualification
