import Init

/-! Regulations for the Implementation of the Tendering and Bidding Law,
2019 revision. Arts. 26(1) and 58 concern different security bases.
Arts. 27, 50 and 51(5) concern two price grounds for rejection.
Amounts are nonnegative integer fen. Only the stated ratios and grounds
are checked. Industry caps, other requirements and the award are out of scope. -/

namespace CnLaw.Semantics.TenderAmounts

inductive SecurityStage where
  | bid
  | performance
  deriving Repr, DecidableEq

def divisor : SecurityStage → Nat
  | .bid => 50
  | .performance => 10

def maximumFen (stage : SecurityStage) (baseFen : Nat) : Nat :=
  baseFen / divisor stage

theorem maximum_iff (stage : SecurityStage) (baseFen amountFen : Nat) :
    amountFen ≤ maximumFen stage baseFen ↔ divisor stage * amountFen ≤ baseFen := by
  cases stage <;> simp [maximumFen, divisor] <;> omega

theorem maximum_boundary (stage : SecurityStage) (baseFen : Nat) :
    divisor stage * maximumFen stage baseFen ≤ baseFen ∧
    baseFen < divisor stage * (maximumFen stage baseFen + 1) := by
  cases stage <;> simp [maximumFen, divisor] <;> omega

inductive SecurityRequirement where
  | unverified
  | notRequired
  | required (amountFen : Nat)
  deriving Repr, DecidableEq

inductive SecurityCheck where
  | requirementUnverified
  | notRequired
  | baseUnverified
  | checked (maximumFen : Nat) (within : Bool)
  deriving Repr, DecidableEq

def checkSecurity (stage : SecurityStage) (requirement : SecurityRequirement)
    (baseFen : Option Nat) : SecurityCheck :=
  match requirement, baseFen with
  | .unverified, _ => .requirementUnverified
  | .notRequired, _ => .notRequired
  | .required _, none => .baseUnverified
  | .required amount, some base =>
    .checked (maximumFen stage base) (decide (amount ≤ maximumFen stage base))

def checkBidSecurity (requirement : SecurityRequirement)
    (estimatedProjectValueFen : Option Nat) : SecurityCheck :=
  checkSecurity .bid requirement estimatedProjectValueFen

def checkPerformanceSecurity (requirement : SecurityRequirement)
    (awardedContractValueFen : Option Nat) : SecurityCheck :=
  checkSecurity .performance requirement awardedContractValueFen

theorem security_missing_or_inapplicable (stage : SecurityStage) (base : Option Nat)
    (amount : Nat) :
    checkSecurity stage .unverified base = .requirementUnverified ∧
    checkSecurity stage .notRequired base = .notRequired ∧
    checkSecurity stage (.required amount) none = .baseUnverified := by
  cases base <;> exact ⟨rfl, rfl, rfl⟩

theorem accepted_security_iff (stage : SecurityStage) (base amount : Nat) :
    checkSecurity stage (.required amount) (some base) =
      .checked (maximumFen stage base) true ↔ divisor stage * amount ≤ base := by
  simp [checkSecurity, maximum_iff]

theorem checked_boundary (stage : SecurityStage) (base : Nat) :
    checkSecurity stage (.required (maximumFen stage base)) (some base) =
      .checked (maximumFen stage base) true ∧
    checkSecurity stage (.required (maximumFen stage base + 1)) (some base) =
      .checked (maximumFen stage base) false := by
  simp [checkSecurity]

theorem zero_base (stage : SecurityStage) (amount : Nat) :
    checkSecurity stage (.required amount) (some 0) = .checked 0 (decide (amount = 0)) := by
  simp [checkSecurity, maximumFen]

inductive PriceCeiling where
  | notSet
  | unverified
  /-- Amount or calculation method in the tender documents, verified under Art. 27. -/
  | verified (maximumFen : Nat)
  deriving Repr, DecidableEq

structure PriceReference where
  benchmarkFen : Nat
  benchmarkRangeFen : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

structure Offer where
  priceFen : Nat
  verifiedCostFen : Option Nat
  ceiling : PriceCeiling
  reference : Option PriceReference := none
  deriving Repr, DecidableEq

structure PriceCheck where
  belowCost : Option Bool
  aboveCeiling : Option Bool
  deriving Repr, DecidableEq

def checkPrice (offer : Offer) : PriceCheck :=
  ⟨offer.verifiedCostFen.map (fun cost => decide (offer.priceFen < cost)),
    match offer.ceiling with
    | .notSet => some false
    | .unverified => none
    | .verified limit => some (decide (limit < offer.priceFen))⟩

/-- A confirmed ground suffices, even if the other ground is unresolved. -/
def PriceCheck.requiresRejection (checks : PriceCheck) : Option Bool :=
  match checks.belowCost, checks.aboveCeiling with
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

theorem rejection_cases (checks : PriceCheck) :
    (checks.requiresRejection = some true ↔
      checks.belowCost = some true ∨ checks.aboveCeiling = some true) ∧
    (checks.requiresRejection = some false ↔
      checks.belowCost = some false ∧ checks.aboveCeiling = some false) ∧
    (checks.requiresRejection = none ↔
      (checks.belowCost = none ∨ checks.aboveCeiling = none) ∧
      checks.belowCost ≠ some true ∧ checks.aboveCeiling ≠ some true) := by
  rcases checks with ⟨_ | (_ | _), _ | (_ | _)⟩ <;> decide

theorem price_reference_irrelevant (offer : Offer) (reference : Option PriceReference) :
    checkPrice { offer with reference := reference } = checkPrice offer := rfl

theorem verified_price_grounds (price cost limit : Nat) (reference : Option PriceReference) :
    ((checkPrice ⟨price, some cost, .verified limit, reference⟩).belowCost = some true ↔
      price < cost) ∧
    ((checkPrice ⟨price, some cost, .verified limit, reference⟩).aboveCeiling = some true ↔
      limit < price) := by
  simp [checkPrice]

theorem price_boundary (cost limit : Nat) (h : cost ≤ limit) :
    (checkPrice ⟨cost, some cost, .verified limit, none⟩).requiresRejection = some false ∧
    (checkPrice ⟨limit, some cost, .verified limit, none⟩).requiresRejection = some false ∧
    (checkPrice ⟨limit + 1, some cost, .verified limit, none⟩).requiresRejection = some true := by
  simp [checkPrice, PriceCheck.requiresRejection, Nat.not_lt_of_ge h,
    show ¬ limit + 1 < cost by omega]

theorem one_fen_below_cost (cost : Nat) (h : 0 < cost) (ceiling : PriceCeiling) :
    (checkPrice ⟨cost - 1, some cost, ceiling, none⟩).requiresRejection = some true := by
  simp [checkPrice, PriceCheck.requiresRejection, show cost - 1 < cost by omega]

theorem price_uncertainty (price : Nat) (cost : Option Nat) (limit : PriceCeiling) :
    (checkPrice ⟨price, none, limit, none⟩).belowCost = none ∧
    (checkPrice ⟨price, cost, .notSet, none⟩).aboveCeiling = some false ∧
    (checkPrice ⟨price, cost, .unverified, none⟩).aboveCeiling = none := ⟨rfl, rfl, rfl⟩

theorem security_examples :
    checkBidSecurity (.required 20000000) (some 1000000000) = .checked 20000000 true ∧
    checkBidSecurity (.required 20000001) (some 1000000000) = .checked 20000000 false ∧
    checkPerformanceSecurity (.required 80000000) (some 800000000) = .checked 80000000 true ∧
    checkPerformanceSecurity (.required 80000001) (some 800000000) = .checked 80000000 false ∧
    checkPerformanceSecurity (.required 90000000) (some 800000000) = .checked 80000000 false ∧
    checkBidSecurity (.required 2) (some 149) = .checked 2 true ∧
    checkBidSecurity (.required 3) (some 149) = .checked 2 false := by decide

theorem price_examples :
    (checkPrice ⟨80000000, some 80000000, .verified 100000000, none⟩).requiresRejection = some false ∧
    (checkPrice ⟨100000000, some 80000000, .verified 100000000, none⟩).requiresRejection = some false ∧
    (checkPrice ⟨79999999, some 80000000, .verified 100000000, none⟩).belowCost = some true ∧
    (checkPrice ⟨100000001, some 80000000, .verified 100000000, none⟩).aboveCeiling = some true ∧
    (checkPrice ⟨90000000, some 80000000, .verified 100000000,
      some ⟨120000000, some (119000000, 121000000)⟩⟩).requiresRejection = some false := by decide

def demoOutput : IO Unit := do
  let bid := checkBidSecurity (.required 20000000) (some 1000000000)
  let performance := checkPerformanceSecurity (.required 90000000) (some 800000000)
  IO.println s!"实施条例第26、58条 保证金核验（分）：投标 {repr bid}，履约 {repr performance}"
  for price in [79999999, 80000000, 90000000, 100000000, 100000001] do
    let result := checkPrice ⟨price, some 80000000, .verified 100000000,
      some ⟨120000000, some (119000000, 121000000)⟩⟩
    IO.println s!"第50、51条 报价{price}分，是否触发成本或限价否决：{repr result.requiresRejection}"

end CnLaw.Semantics.TenderAmounts
