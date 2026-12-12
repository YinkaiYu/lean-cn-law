import CnLaw.Generated.CivilCommercial.EnterpriseBankruptcyLaw
import CnLaw.Generated.CivilCommercial.BankruptcyInterp2
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-!
# 债务人占有的他人财产毁损、灭失后，取回与损失债权的分流

《企业破产法》（2007 年 6 月 1 日施行）第 38 条、第 42 条第 5 项，
最高法破产法规定（二）（2020 年修正，2021 年 1 月 1 日施行）第 32 条。
限已受理破产申请、权属及占有关系已核实、权利人依法主张取回且无其他特别限制的场景。
第 32 条第 3 款不足额处原文为“赔偿物”，此处按前三款联读，将赔偿金的不足部分也纳入分流。
loss 为经外部核定的损失。受理前毁损、灭失时，须已查明权利人对债务人依法享有
与未弥补余额等额的损失债权。受理后须另录入已核定的赔偿债务金额，并与未弥补余额比对。
本模型不认定赔偿责任成立。
单笔损失至多对应一项已核定的补偿，金额以分计。不计算实际清偿额或第 33 条补充责任。
-/
namespace CnLaw.Semantics.Bankruptcy.SubstituteRecovery

open Generated

theorem sources :
    (TextPosition.ofPath? corpusDigest? EnterpriseBankruptcyLaw.sec_38 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? EnterpriseBankruptcyLaw.sec_42 [1, 5]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? BankruptcyInterp2.sec_32 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? BankruptcyInterp2.sec_32 [2, 1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? BankruptcyInterp2.sec_32 [2, 2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? BankruptcyInterp2.sec_32 [3]).isSome = true := by
  decide

/-- 交付均指交付给债务人。只有代偿物在交付后还要区分能否与债务人财产分开。 -/
inductive Proceeds where
  | absent
  | insurance (delivered : Bool)
  | compensation (delivered : Bool)
  | substitutePending
  | substituteDelivered (separable : Bool)
  deriving DecidableEq, Repr

/-- 时点取财产毁损、灭失时。受理后须分开核实管理人或相关人员执行职务致损的因果关系
及由此依法产生的赔偿债务（分）。未知金额记为 none，不能直接填入损失额。 -/
inductive Damage where
  | beforeAcceptance
  | afterAcceptance (causedInDuties : Option Bool) (assessedDebtFen : Option Nat)
  | timingUnknown
  deriving DecidableEq, Repr

structure Allocation where
  reclaimFen : Nat
  ordinaryFen : Nat
  commonBenefitFen : Nat
  reviewFen : Nat
  deriving DecidableEq, Repr

/-- 第 32 条第 1 款。尚未交付的三类补偿以及已交付且可区分的代偿物。 -/
def reclaimable : Proceeds → Bool
  | .absent => false
  | .insurance delivered | .compensation delivered => !delivered
  | .substitutePending => true
  | .substituteDelivered separable => separable

/-- 第 32 条第 2、3 款。受理前分支只分类已成立的损失债权。
受理后须职务致损及等额赔偿债务均已核实。金额待定或不等额时，整个余额留待另核。 -/
private def route (reclaim rest : Nat) : Damage → Allocation
  | .beforeAcceptance => ⟨reclaim, rest, 0, 0⟩
  | other =>
    if other = .afterAcceptance (some true) (some rest) then ⟨reclaim, 0, rest, 0⟩
    else ⟨reclaim, 0, 0, rest⟩

/-- 受理前须已依法形成与未弥补余额等额的债权。受理后以独立核定的债额验算等额条件。限正损失且补偿未超过损失，未获补偿须记零，有补偿须记正值。超出范围返回 none。
仅实际可取回部分从损失中扣除，不将已交付的保险金或赔偿金误作已向权利人清偿。 -/
def allocate (loss value : Nat) (p : Proceeds) (d : Damage) : Option Allocation :=
  if loss = 0 ∨ loss < value ∨ ¬ (p = .absent ↔ value = 0) then none
  else
    let reclaim := if reclaimable p then value else 0
    some (route reclaim (loss - reclaim) d)

theorem invalid_iff (loss value : Nat) (p : Proceeds) (d : Damage) :
    allocate loss value p d = none ↔
      loss = 0 ∨ loss < value ∨ (p = .absent ∧ value ≠ 0) ∨ (p ≠ .absent ∧ value = 0) := by
  unfold allocate
  split <;> simp_all <;> grind

theorem reclaimable_iff (p : Proceeds) :
    reclaimable p = true ↔
      p = .insurance false ∨ p = .compensation false ∨ p = .substitutePending ∨
      p = .substituteDelivered true := by
  cases p <;> simp [reclaimable]

/-- 同一笔损失不得既取回又全额申报，待核部分也不丢失。 -/
theorem conserved (loss value : Nat) (p : Proceeds) (d : Damage) (a : Allocation)
    (h : allocate loss value p d = some a) :
    a.reclaimFen + a.ordinaryFen + a.commonBenefitFen + a.reviewFen = loss := by
  unfold allocate at h
  split at h
  · contradiction
  · obtain rfl := (Option.some.inj h).symm
    cases d <;> by_cases hr : reclaimable p = true <;> simp [route, hr] <;> first | omega | split <;> simp <;> omega

/-- 给定合法输入，同时刻画可取回额与剩余损失的三条互斥处理路径。 -/
theorem components (loss value : Nat) (p : Proceeds) (d : Damage) (a : Allocation)
    (h : allocate loss value p d = some a) :
    a.reclaimFen = (if reclaimable p then value else 0) ∧
    a.ordinaryFen = (if d = .beforeAcceptance then loss - a.reclaimFen else 0) ∧
    a.commonBenefitFen =
      (if d = .afterAcceptance (some true) (some (loss - a.reclaimFen)) then loss - a.reclaimFen else 0) ∧
    a.reviewFen =
      (if d = .beforeAcceptance ∨ d = .afterAcceptance (some true) (some (loss - a.reclaimFen)) then 0
       else loss - a.reclaimFen) := by
  unfold allocate at h
  split at h
  · contradiction
  · obtain rfl := (Option.some.inj h).symm
    generalize hx : (if reclaimable p then value else 0) = r
    cases d <;> simp [route] <;> split <;> simp

/-- 未获补偿时，受理前以成立全额损失债权为前提，受理后还须核对职务因果关系和债额。 -/
theorem no_proceeds (loss : Nat) (positive : 0 < loss) :
    allocate loss 0 .absent .beforeAcceptance = some ⟨0, loss, 0, 0⟩ ∧
    allocate loss 0 .absent (.afterAcceptance (some true) (some loss)) = some ⟨0, 0, loss, 0⟩ ∧
    allocate loss 0 .absent (.afterAcceptance (some false) (some loss)) = some ⟨0, 0, 0, loss⟩ ∧
    allocate loss 0 .absent (.afterAcceptance none (some loss)) = some ⟨0, 0, 0, loss⟩ ∧
    allocate loss 0 .absent .timingUnknown = some ⟨0, 0, 0, loss⟩ := by
  simp [allocate, reclaimable, route, Nat.ne_of_gt positive]

theorem full_recovery (loss : Nat) (p : Proceeds) (d : Damage)
    (positive : 0 < loss) (can : reclaimable p = true) :
    allocate loss loss p d = some ⟨loss, 0, 0, 0⟩ := by
  have hn : p ≠ .absent := by intro h; subst p; contradiction
  simp [allocate, can, hn, Nat.ne_of_gt positive]
  cases d <;> simp [route] <;> split <;> rfl

/-- 每一分可取回的代偿物都缩小待分流额。 -/
theorem last_fen (n : Nat) :
    allocate (n + 2) (n + 1) (.substituteDelivered true) (.afterAcceptance (some true) (some 1)) =
      some ⟨n + 1, 0, 1, 0⟩ := by
  simp [allocate, reclaimable, route]

/-- 职务因果关系本身不能确定债额。仅核定 70 分时，不把 100 分都计作共益债务。 -/
theorem debt_requires_review (loss value : Nat) (p : Proceeds) (debt : Option Nat)
    (valid : 0 < loss ∧ value ≤ loss ∧ (p = .absent ↔ value = 0))
    (mismatch : debt ≠ some (loss - (if reclaimable p then value else 0))) :
    let r := if reclaimable p then value else 0
    allocate loss value p (.afterAcceptance (some true) debt) =
      some ⟨r, 0, 0, loss - r⟩ := by
  simp [allocate, Nat.ne_of_gt valid.1, Nat.not_lt.mpr valid.2.1, valid.2.2, route, mismatch]

example :
    allocate 100 0 .absent (.afterAcceptance (some true) (some 70)) = some ⟨0, 0, 0, 100⟩ ∧
    allocate 100 0 .absent (.afterAcceptance (some true) none) = some ⟨0, 0, 0, 100⟩ ∧
    allocate 100 70 (.insurance false) (.afterAcceptance (some true) (some 100)) =
      some ⟨70, 0, 0, 30⟩ := by
  decide

theorem delivery_boundary :
    allocate 100 70 (.substituteDelivered true) .beforeAcceptance = some ⟨70, 30, 0, 0⟩ ∧
    allocate 100 70 (.substituteDelivered false) .beforeAcceptance = some ⟨0, 100, 0, 0⟩ ∧
    allocate 100 70 (.insurance true) .beforeAcceptance = some ⟨0, 100, 0, 0⟩ ∧
    allocate 100 70 (.insurance false) (.afterAcceptance (some true) (some 30)) = some ⟨70, 0, 30, 0⟩ ∧
    allocate 100 70 (.compensation false) .beforeAcceptance = some ⟨70, 30, 0, 0⟩ ∧
    allocate 100 70 (.compensation true) (.afterAcceptance none none) = some ⟨0, 0, 0, 100⟩ ∧
    allocate 100 70 .substitutePending .timingUnknown = some ⟨70, 0, 0, 30⟩ := by
  decide

/-- 同等价值的代偿物与保险金交付后，取回与普通债权的金额不同。 -/
def demoOutput : IO Unit := do
  let substitute := allocate 100 70 (.substituteDelivered true) .beforeAcceptance
  let insurance := allocate 100 70 (.insurance true) .beforeAcceptance
  IO.println s!"    - 受理前损失 100 分，已交付的可区分代偿物 {repr substitute}，已交付保险金 {repr insurance}"

end CnLaw.Semantics.Bankruptcy.SubstituteRecovery
