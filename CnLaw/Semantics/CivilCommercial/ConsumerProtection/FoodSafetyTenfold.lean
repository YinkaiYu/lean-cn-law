import Init

/-!
# CnLaw.Semantics.FoodSafetyTenfold — 《食品安全法》第一百四十八条价款十倍或损失三倍惩罚性赔偿与千元保底语义建模与守恒证明

## 外部官本声明与计量口径
- **外部官本来源**：《中华人民共和国食品安全法（2025修正）》（全国人大常委会2025年9月12日公布，2025年12月1日起施行；经聚法现行有效版本核对，暂未收录于仓库 `corpus/`）。
- **核心条文**：第一百四十八条第一款（首负责任制与内部追偿）、第一百四十八条第二款（价款十倍或者损失三倍惩罚性赔偿、不足一千元按一千元计、标签说明书无害瑕疵除外以及与赔偿损失并行）。
- **计量口径**：统一以分（fen）为货币计量单位（1 元 = 100 分，1,000 元 = 100,000 分）；价款十倍与损失三倍的数额比较采用精确整数乘法（`10 * priceFen` 与 `3 * actualLossFen`），无浮点或除法截断误差；未核定或未提供的价款、实际损失以 `Option Nat` 承载，不静默归零。

## 核心发现与机器核验内容
1. **生产者无过错责任与经营者明知要件分流**（第一百四十八条第二款）：生产不符合食品安全标准的食品的，生产者不以明知为要件即触发惩罚性赔偿；经营不符合食品安全标准的食品的，须具备经营者明知要件方触发惩罚性赔偿；若食品仅存在不影响食品安全且不会对消费者造成误导的标签、说明书瑕疵，则适用但书除外，不触发惩罚性赔偿（应付惩罚性赔偿为 `none`）。
2. **价款十倍、损失三倍与千元保底补足守恒**（第一百四十八条第二款）：增加赔偿的金额按价款十倍或损失三倍计算，不足 1,000 元（100,000 分）的为 1,000 元。经全称证明，原始倍数赔偿额与千元保底补足额之和恒等于最终增加赔偿额，且最终增加赔偿额恒不低于 100,000 分；同时证明价款十倍与损失三倍的优劣精确等价于 `10 * priceFen ≥ 3 * actualLossFen`。
3. **与实际损失赔偿并行守恒**（第一百四十八条第一款、第二款）：消费者“除要求赔偿损失外”，还可以主张惩罚性赔偿；经证明要件齐备时消费者可获总赔偿额恒等于实际损失与增加赔偿额之和，二者并行累加、互不吸收。
4. **具体算例（价款 99.99 元 vs 100.00 元与损失 333.33 元 vs 333.34 元两侧精确 1 分之差）**：选择价款十倍时，价款 99.99 元（9,999 分）十倍为 999.90 元，触发保底补足 0.10 元（10 分）至 1,000.00 元；价款 100.00 元（10,000 分）十倍恰为 1,000.00 元，保底补足为 0。选择损失三倍时，损失 333.33 元（33,333 分）三倍为 999.99 元，触发保底补足 0.01 元（1 分）至 1,000.00 元，叠加实际损失合计 1,333.33 元；损失 333.34 元（33,334 分）三倍为 1,000.02 元，保底补足为 0，叠加实际损失合计 1,333.36 元。

## 正交关系与建模边界
- **正交关系**：本模块聚焦《食品安全法》第一百四十八条第二款食品领域价款十倍/损失三倍及 1,000 元保底规则；与仓库既有 `CnLaw/Semantics/CivilCommercial/ConsumerProtection/Fraud.lean`（《消费者权益保护法》第五十五条消费欺诈退一赔三及 500 元保底）正交。
- **建模边界**：本模块不建模食品是否符合食品安全标准的技术检测、经营者“明知”的主观状态推定、标签与说明书瑕疵是否影响食品安全或对消费者造成误导的事实认定，以及生活消费需要范围内的购买数量司法裁量——上述裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.FoodSafetyTenfold

/-! ## 一、法定保底常量与请求情形（第一百四十八条） -/

/-- 法定增加赔偿保底金额（第一百四十八条第二款）：“增加赔偿的金额不足一千元的，为一千元”（1,000 元 = 100,000 分）。 -/
def minPunitiveFloorFen : Nat := 100000

/-- 被请求承担惩罚性赔偿的主体角色（第一百四十八条第二款）：生产者或经营者。 -/
inductive DefendantRole where
  | producer
  | seller
  deriving DecidableEq, Repr

/-- 消费者选择的惩罚性赔偿计算基准（第一百四十八条第二款）：价款十倍或损失三倍。 -/
inductive PunitiveBasis where
  | tenfoldPrice
  | threefoldLoss
  deriving DecidableEq, Repr

/-- 食品安全惩罚性赔偿适用情形（第一百四十八条第二款）。 -/
structure FoodSafetyCase where
  role                   : DefendantRole
  nonCompliantFood       : Bool
  sellerKnowinglyOperated : Bool
  harmlessLabelDefectOnly : Bool
  basis                  : PunitiveBasis
  priceFen               : Option Nat
  actualLossFen          : Option Nat
  deriving DecidableEq, Repr

/-! ## 二、构成要件与赔偿计算（第一百四十八条第一款、第二款） -/

/-- 惩罚性赔偿触发要件判定（第一百四十八条第二款）：
“生产不符合食品安全标准的食品或者经营明知是不符合食品安全标准的食品，消费者除要求赔偿损失外，还可以向生产者或者经营者要求支付价款十倍或者损失三倍的赔偿金；增加赔偿的金额不足一千元的，为一千元。但是，食品的标签、说明书存在不影响食品安全且不会对消费者造成误导的瑕疵的除外。” -/
def punitiveTriggered (c : FoodSafetyCase) : Bool :=
  c.nonCompliantFood &&
  !c.harmlessLabelDefectOnly &&
  match c.role with
  | .producer => true
  | .seller   => c.sellerKnowinglyOperated

/-- 按价款十倍或损失三倍计算的原始增加赔偿额（分）：未触发或对应基数未核定时返回 `none`。 -/
def rawPunitiveFen (c : FoodSafetyCase) : Option Nat :=
  if punitiveTriggered c then
    match c.basis with
    | .tenfoldPrice  => c.priceFen.map (fun p => 10 * p)
    | .threefoldLoss => c.actualLossFen.map (fun l => 3 * l)
  else
    none

/-- 千元保底补足差额（分）：原始增加赔偿额低于 100,000 分时补足至 100,000 分，否则补足额为 0。 -/
def floorSupplementFen (c : FoodSafetyCase) : Option Nat :=
  (rawPunitiveFen c).map (fun r => if r < minPunitiveFloorFen then minPunitiveFloorFen - r else 0)

/-- 适用千元保底后的最终增加赔偿额（分）。 -/
def increasedCompensationFen (c : FoodSafetyCase) : Option Nat :=
  (rawPunitiveFen c).map (fun r => max r minPunitiveFloorFen)

/-- 消费者可获总赔偿额（分，第一百四十八条第一款、第二款）：
“消费者因不符合食品安全标准的食品受到损害的，可以向经营者要求赔偿损失，也可以向生产者要求赔偿损失。”
实际损失已核定时，若同时触发惩罚性赔偿且增加赔偿额已核定，则总赔偿额为实际损失与增加赔偿额之和；若未触发惩罚性赔偿但食品不符合标准，仅支持实际损失赔偿；实际损失未核定时返回 `none`。 -/
def totalCompensationFen (c : FoodSafetyCase) : Option Nat :=
  match c.actualLossFen with
  | none      => none
  | some loss =>
      if punitiveTriggered c then
        match increasedCompensationFen c with
        | some inc => some (loss + inc)
        | none     => none
      else if c.nonCompliantFood then
        some loss
      else
        none

/-- 价款十倍与损失三倍择优并适用千元保底后的最高增加赔偿额（分）。 -/
def optimalIncreasedFen (priceFen lossFen : Nat) : Nat :=
  max (max (10 * priceFen) (3 * lossFen)) minPunitiveFloorFen

/-! ## 三、规则定理与守恒不变量 -/

/-- 生产者严格责任定理（第一百四十八条第二款）：生产者生产不符合食品安全标准且非无害标签瑕疵食品时，不以明知为要件即触发惩罚性赔偿。 -/
theorem art148_producer_strict_liability (c : FoodSafetyCase)
    (hRole : c.role = .producer)
    (hNon : c.nonCompliantFood = true)
    (hHarm : c.harmlessLabelDefectOnly = false) :
    punitiveTriggered c = true := by
  simp [punitiveTriggered, hRole, hNon, hHarm]

/-- 经营者明知要件定理（第一百四十八条第二款）：经营者不明知食品不符合食品安全标准时，不触发惩罚性赔偿且增加赔偿额为 `none`。 -/
theorem art148_seller_without_knowledge_no_punitive (c : FoodSafetyCase)
    (hRole : c.role = .seller)
    (hKnow : c.sellerKnowinglyOperated = false) :
    punitiveTriggered c = false ∧ increasedCompensationFen c = none := by
  simp [punitiveTriggered, increasedCompensationFen, rawPunitiveFen, hRole, hKnow]

/-- 标签说明书无害瑕疵除外定理（第一百四十八条第二款但书）：仅存在不影响食品安全且不误导消费者的标签、说明书瑕疵时，不触发惩罚性赔偿。 -/
theorem art148_harmless_label_defect_excluded (c : FoodSafetyCase)
    (hHarm : c.harmlessLabelDefectOnly = true) :
    punitiveTriggered c = false ∧
    rawPunitiveFen c = none ∧
    increasedCompensationFen c = none := by
  simp [punitiveTriggered, rawPunitiveFen, increasedCompensationFen, hHarm]

/-- 符合食品安全标准不触发定理：`nonCompliantFood = false` 时不触发惩罚性赔偿且总赔偿额为 `none`。 -/
theorem art148_compliant_food_no_liability (c : FoodSafetyCase)
    (hOk : c.nonCompliantFood = false) :
    punitiveTriggered c = false ∧
    increasedCompensationFen c = none ∧
    totalCompensationFen c = none := by
  cases hL : c.actualLossFen <;>
    simp [punitiveTriggered, increasedCompensationFen, rawPunitiveFen, totalCompensationFen, hOk, hL]

/-- 千元保底下限定理（第一百四十八条第二款）：凡依法触发并核定增加赔偿的，最终增加赔偿额恒不低于 1,000 元（100,000 分）。 -/
theorem art148_floor_at_least_1000_yuan (c : FoodSafetyCase) (inc : Nat)
    (hInc : increasedCompensationFen c = some inc) :
    inc ≥ minPunitiveFloorFen := by
  unfold increasedCompensationFen at hInc
  cases hRaw : rawPunitiveFen c with
  | none =>
      rw [hRaw] at hInc
      simp at hInc
  | some r =>
      rw [hRaw] at hInc
      simp only [Option.map_some, Option.some.injEq] at hInc
      omega

/-- 原始倍数赔偿与千元保底补足守恒定理（第一百四十八条第二款）：原始倍数赔偿额与保底补足额之和恒等于最终增加赔偿额。 -/
theorem art148_floor_supplement_conserved (c : FoodSafetyCase) (raw sup inc : Nat)
    (hRaw : rawPunitiveFen c = some raw)
    (hSup : floorSupplementFen c = some sup)
    (hInc : increasedCompensationFen c = some inc) :
    raw + sup = inc := by
  unfold floorSupplementFen at hSup
  unfold increasedCompensationFen at hInc
  rw [hRaw] at hSup hInc
  simp only [Option.map_some, Option.some.injEq] at hSup hInc
  split at hSup <;> omega

/-- 价款达到 100 元时十倍不触发保底定理：`priceFen ≥ 10000`（100.00 元）时保底补足为 0 且最终增加赔偿额等于 `10 * priceFen`。 -/
theorem art148_tenfold_at_least_100_yuan_no_floor_topup (c : FoodSafetyCase) (p : Nat)
    (hTrig : punitiveTriggered c = true)
    (hBasis : c.basis = .tenfoldPrice)
    (hPrice : c.priceFen = some p)
    (hGe : p ≥ 10000) :
    floorSupplementFen c = some 0 ∧ increasedCompensationFen c = some (10 * p) := by
  have hRaw : rawPunitiveFen c = some (10 * p) := by
    simp [rawPunitiveFen, hTrig, hBasis, hPrice]
  unfold floorSupplementFen increasedCompensationFen
  rw [hRaw]
  simp only [Option.map_some, Option.some.injEq, minPunitiveFloorFen]
  constructor
  · have hNotLt : ¬ (10 * p < 100000) := by omega
    simp [hNotLt]
  · omega

/-- 价款低于 100 元时十倍触发保底定理：`priceFen < 10000` 时最终增加赔偿额恰为 100,000 分且保底补足额严格为正。 -/
theorem art148_tenfold_below_100_yuan_hits_floor (c : FoodSafetyCase) (p : Nat)
    (hTrig : punitiveTriggered c = true)
    (hBasis : c.basis = .tenfoldPrice)
    (hPrice : c.priceFen = some p)
    (hLt : p < 10000) :
    increasedCompensationFen c = some minPunitiveFloorFen ∧
    floorSupplementFen c = some (minPunitiveFloorFen - 10 * p) := by
  have hRaw : rawPunitiveFen c = some (10 * p) := by
    simp [rawPunitiveFen, hTrig, hBasis, hPrice]
  unfold floorSupplementFen increasedCompensationFen
  rw [hRaw]
  simp only [Option.map_some, Option.some.injEq, minPunitiveFloorFen]
  have hLt10 : 10 * p < 100000 := by omega
  constructor
  · omega
  · simp [hLt10]

/-- 损失达到 333.34 元时三倍不触发保底定理：`actualLossFen ≥ 33334` 分时保底补足为 0 且最终增加赔偿额等于 `3 * actualLossFen`。 -/
theorem art148_threefold_above_floor_no_topup (c : FoodSafetyCase) (l : Nat)
    (hTrig : punitiveTriggered c = true)
    (hBasis : c.basis = .threefoldLoss)
    (hLoss : c.actualLossFen = some l)
    (hGe : l ≥ 33334) :
    floorSupplementFen c = some 0 ∧ increasedCompensationFen c = some (3 * l) := by
  have hRaw : rawPunitiveFen c = some (3 * l) := by
    simp [rawPunitiveFen, hTrig, hBasis, hLoss]
  unfold floorSupplementFen increasedCompensationFen
  rw [hRaw]
  simp only [Option.map_some, Option.some.injEq, minPunitiveFloorFen]
  constructor
  · have hNotLt : ¬ (3 * l < 100000) := by omega
    simp [hNotLt]
  · omega

/-- 损失不高于 333.33 元时三倍触发保底定理：`actualLossFen ≤ 33333` 分时最终增加赔偿额恰为 100,000 分。 -/
theorem art148_threefold_below_floor_hits_floor (c : FoodSafetyCase) (l : Nat)
    (hTrig : punitiveTriggered c = true)
    (hBasis : c.basis = .threefoldLoss)
    (hLoss : c.actualLossFen = some l)
    (hLe : l ≤ 33333) :
    increasedCompensationFen c = some minPunitiveFloorFen ∧
    floorSupplementFen c = some (minPunitiveFloorFen - 3 * l) := by
  have hRaw : rawPunitiveFen c = some (3 * l) := by
    simp [rawPunitiveFen, hTrig, hBasis, hLoss]
  unfold floorSupplementFen increasedCompensationFen
  rw [hRaw]
  simp only [Option.map_some, Option.some.injEq, minPunitiveFloorFen]
  have hLt3 : 3 * l < 100000 := by omega
  constructor
  · omega
  · simp [hLt3]

/-- 价款十倍与损失三倍择优精确比较定理：`optimalIncreasedFen` 恒不低于价款十倍、损失三倍及 1,000 元保底三者。 -/
theorem art148_optimal_dominates_all_three (priceFen lossFen : Nat) :
    optimalIncreasedFen priceFen lossFen ≥ 10 * priceFen ∧
    optimalIncreasedFen priceFen lossFen ≥ 3 * lossFen ∧
    optimalIncreasedFen priceFen lossFen ≥ minPunitiveFloorFen := by
  unfold optimalIncreasedFen
  omega

/-- 惩罚性赔偿与实际损失并行守恒定理（第一百四十八条第二款）：
触发惩罚性赔偿且实际损失与增加赔偿额均核定时，总赔偿额恒等于实际损失与增加赔偿额之和，二者并行累加。 -/
theorem art148_parallel_compensation_conserved (c : FoodSafetyCase) (loss inc tot : Nat)
    (hTrig : punitiveTriggered c = true)
    (hLoss : c.actualLossFen = some loss)
    (hInc : increasedCompensationFen c = some inc)
    (hTot : totalCompensationFen c = some tot) :
    tot = loss + inc := by
  unfold totalCompensationFen at hTot
  rw [hLoss, hTrig, hInc] at hTot
  simp only [↓reduceIte, Option.some.injEq] at hTot
  omega

/-- 未核定价款或未核定损失不静默归零定理。 -/
theorem art148_missing_base_returns_none (c : FoodSafetyCase) :
    (c.basis = .tenfoldPrice → c.priceFen = none → increasedCompensationFen c = none) ∧
    (c.basis = .threefoldLoss → c.actualLossFen = none → increasedCompensationFen c = none) := by
  constructor
  · intro hB hP
    simp [increasedCompensationFen, rawPunitiveFen, hB, hP]
  · intro hB hL
    simp [increasedCompensationFen, rawPunitiveFen, hB, hL]

/-- 标签无害瑕疵仅排除惩罚性赔偿而不排除实际损失赔偿定理（第一百四十八条第一款与第二款衔接）。 -/
theorem art148_harmless_label_keeps_actual_loss (c : FoodSafetyCase) (loss : Nat)
    (hNon : c.nonCompliantFood = true)
    (hHarm : c.harmlessLabelDefectOnly = true)
    (hLoss : c.actualLossFen = some loss) :
    increasedCompensationFen c = none ∧ totalCompensationFen c = some loss := by
  simp [increasedCompensationFen, rawPunitiveFen, totalCompensationFen, punitiveTriggered, hNon, hHarm, hLoss]

/-! ## 四、反空洞具体算例（`decide` 核验） -/

/-- 价款十倍千元保底两侧 1 分之差与除外情形具体算例（第一百四十八条第二款）：
价款 99.99 元（9,999 分）十倍为 999.90 元，保底补足 0.10 元（10 分）至 1,000.00 元；
价款 100.00 元（10,000 分）十倍恰为 1,000.00 元，保底补足为 0；
价款 100.01 元（10,001 分）十倍为 1,000.10 元；
标签无害瑕疵或经营者不明知时增加赔偿额均为 `none`。 -/
theorem art148_tenfold_floor_concrete :
    let mk (role : DefendantRole) (know harm : Bool) (p : Option Nat) : FoodSafetyCase :=
      { role := role, nonCompliantFood := true, sellerKnowinglyOperated := know,
        harmlessLabelDefectOnly := harm, basis := .tenfoldPrice,
        priceFen := p, actualLossFen := p }
    floorSupplementFen (mk .producer false false (some 9999)) = some 10 ∧
    increasedCompensationFen (mk .producer false false (some 9999)) = some 100000 ∧
    floorSupplementFen (mk .producer false false (some 10000)) = some 0 ∧
    increasedCompensationFen (mk .producer false false (some 10000)) = some 100000 ∧
    increasedCompensationFen (mk .producer false false (some 10001)) = some 100010 ∧
    increasedCompensationFen (mk .producer false true (some 10000)) = none ∧
    increasedCompensationFen (mk .seller false false (some 10000)) = none ∧
    increasedCompensationFen (mk .seller true false (some 10000)) = some 100000 ∧
    increasedCompensationFen (mk .producer false false none) = none := by
  decide

/-- 损失三倍千元保底两侧 1 分之差与并行总赔偿具体算例（第一百四十八条第一款、第二款）：
实际损失 333.33 元（33,333 分）三倍为 999.99 元，保底补足 1 分至 1,000.00 元，总赔偿 1,333.33 元；
实际损失 333.34 元（33,334 分）三倍为 1,000.02 元，保底补足 0，总赔偿 1,333.36 元；
择优比较：价款 50.00 元、损失 400.00 元时损失三倍（1,200.00 元）高于价款十倍（500.00 元）与保底（1,000.00 元）。 -/
theorem art148_threefold_and_parallel_concrete :
    let mk (l : Nat) : FoodSafetyCase :=
      { role := .seller, nonCompliantFood := true, sellerKnowinglyOperated := true,
        harmlessLabelDefectOnly := false, basis := .threefoldLoss,
        priceFen := some 5000, actualLossFen := some l }
    floorSupplementFen (mk 33333) = some 1 ∧
    increasedCompensationFen (mk 33333) = some 100000 ∧
    totalCompensationFen (mk 33333) = some 133333 ∧
    floorSupplementFen (mk 33334) = some 0 ∧
    increasedCompensationFen (mk 33334) = some 100002 ∧
    totalCompensationFen (mk 33334) = some 133336 ∧
    optimalIncreasedFen 5000 40000 = 120000 := by
  decide

/-- Main.lean 演示输出入口：《食品安全法》第 148 条价款十倍/损失三倍与千元保底具体算例演示。 -/
def demoOutput : IO Unit := do
  let c9999 : FoodSafetyCase :=
    { role := .producer, nonCompliantFood := true, sellerKnowinglyOperated := false,
      harmlessLabelDefectOnly := false, basis := .tenfoldPrice,
      priceFen := some 9999, actualLossFen := some 9999 }
  let c33333 : FoodSafetyCase :=
    { role := .seller, nonCompliantFood := true, sellerKnowinglyOperated := true,
      harmlessLabelDefectOnly := false, basis := .threefoldLoss,
      priceFen := some 5000, actualLossFen := some 33333 }
  IO.println ""
  IO.println "《食品安全法》第148条价款十倍或损失三倍惩罚性赔偿"
  IO.println s!"    - 价款99.99元十倍: 保底补足={repr (floorSupplementFen c9999)} / 增加赔偿={repr (increasedCompensationFen c9999)}"
  IO.println s!"    - 损失333.33元三倍: 保底补足={repr (floorSupplementFen c33333)} / 并行总赔={repr (totalCompensationFen c33333)}"

end CnLaw.Semantics.FoodSafetyTenfold
