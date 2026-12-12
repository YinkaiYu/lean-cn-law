import Init

/-! Ministry of Finance Order No. 87, Art. 31(1)–(2), effective 2017-10-01.
Input is one ordinary single-product goods tender within one contract.
No policy-based price adjustment applies. The purchaser or the evaluation
committee it entrusts must resolve any tie. This model does not select a winner. -/
namespace CnLaw.Semantics.ProcurementSameBrand

inductive Method where
  | lowestEvaluatedPrice | comprehensiveScoring
  deriving DecidableEq, Repr

structure Bid where
  bidder : Nat
  brand : Nat
  qualificationPassed : Bool
  conformityPassed : Bool
  /-- Applicable verified price after any required arithmetic correction and
  bidder confirmation under Arts. 54 and 59. Unconfirmed corrections that
  invalidate a bid are resolved outside this comparison. -/
  priceFen : Nat
  /-- Verified exact, nonnegative score units, at one common scale for the tender. -/
  scoreUnits : Nat
  deriving DecidableEq, Repr

def passed (bid : Bid) : Bool := bid.qualificationPassed && bid.conformityPassed

def noWorse (method : Method) (bid rival : Bid) : Bool :=
  match method with
  | .lowestEvaluatedPrice => decide (bid.priceFen ≤ rival.priceFen)
  | .comprehensiveScoring => decide (rival.scoreUnits ≤ bid.scoreUnits)

/-- Raw comparison pool before a tie decision. Public decisions below first
check that every bidder occurs at most once in the contract roster. -/
def eligible (method : Method) (bids : List Bid) (brand : Nat) : List Bid :=
  bids.filter fun bid =>
    passed bid && decide (bid.brand = brand) &&
    bids.all (fun rival =>
      !(passed rival && decide (rival.brand = brand)) || noWorse method bid rival)

inductive TieProcedure where
  | perTenderDocuments | randomDraw
  deriving DecidableEq, Repr

inductive BrandSelection where
  | duplicateBidder
  | noEligibleBid
  | selected (bid : Bid)
  | needsTieDecision (procedure : TieProcedure)
  deriving DecidableEq, Repr

/-- All tied candidates remain in the comparison pool. -/
def selectBrand (method : Method) (bids : List Bid) (brand : Nat)
    (documentsSpecifyTieProcedure : Bool) : BrandSelection :=
  if ¬ (bids.map Bid.bidder).Nodup then .duplicateBidder
  else
    match eligible method bids brand with
    | [] => .noEligibleBid
    | [bid] => .selected bid
    | _ :: _ :: _ => .needsTieDecision
        (if documentsSpecifyTieProcedure then .perTenderDocuments else .randomDraw)

inductive BidEffect where
  | duplicateBidder
  | participatesInEvaluation
  | eligibleForRecommendation
  | invalidBySameBrandRule
  | excludedFromRecommendation
  | awaitsTieDecision (procedure : TieProcedure)
  | outsideScreenedRoster
  deriving DecidableEq, Repr

/-- Outcome under this brand rule alone, before any required tie decision. -/
def bidEffect (method : Method) (bids : List Bid) (bid : Bid)
    (documentsSpecifyTieProcedure : Bool) : BidEffect :=
  if ¬ (bids.map Bid.bidder).Nodup then .duplicateBidder
  else if bid ∉ bids ∨ !passed bid then .outsideScreenedRoster
  else if bid ∉ eligible method bids bid.brand then
    match method with
    | .lowestEvaluatedPrice => .invalidBySameBrandRule
    | .comprehensiveScoring => .excludedFromRecommendation
  else
    match selectBrand method bids bid.brand documentsSpecifyTieProcedure with
    | .duplicateBidder => .duplicateBidder
    | .noEligibleBid => .outsideScreenedRoster
    | .needsTieDecision p => .awaitsTieDecision p
    | .selected _ =>
      match method with
      | .lowestEvaluatedPrice => .participatesInEvaluation
      | .comprehensiveScoring => .eligibleForRecommendation

theorem eligible_iff (method : Method) (bids : List Bid) (brand : Nat) (bid : Bid) :
    bid ∈ eligible method bids brand ↔
      bid ∈ bids ∧ passed bid = true ∧ bid.brand = brand ∧
      ∀ rival ∈ bids, passed rival = true → rival.brand = brand → noWorse method bid rival = true := by
  simp [eligible, List.all_eq_true, Bool.or_eq_true, and_assoc]
  grind

theorem candidates_order_invariant (method : Method) {xs ys : List Bid} (perm : xs.Perm ys)
    (brand : Nat) (bid : Bid) :
    bid ∈ eligible method xs brand ↔ bid ∈ eligible method ys brand := by
  simp only [eligible_iff, perm.mem_iff]

theorem selection_order_invariant (method : Method) {xs ys : List Bid} (perm : xs.Perm ys)
    (brand : Nat) (documented : Bool) :
    selectBrand method xs brand documented = selectBrand method ys brand documented := by
  have pool : (eligible method xs brand).Perm (eligible method ys brand) := by
    simp only [eligible, perm.all_eq]
    exact perm.filter _
  simp only [selectBrand, (perm.map Bid.bidder).nodup_iff]
  split
  · rfl
  · generalize eligible method xs brand = left, eligible method ys brand = right at pool ⊢
    match left, right with
    | [], r => rw [pool.symm.eq_nil]
    | l, [] => rw [pool.eq_nil]
    | [_], r => rw [pool.singleton_eq]
    | l, [_] => rw [pool.eq_singleton]
    | _ :: _ :: _, _ :: _ :: _ => rfl

theorem effect_order_invariant (method : Method) {xs ys : List Bid} (perm : xs.Perm ys)
    (bid : Bid) (documented : Bool) :
    bidEffect method xs bid documented = bidEffect method ys bid documented := by
  simp only [bidEffect, (perm.map Bid.bidder).nodup_iff, perm.mem_iff,
    candidates_order_invariant method perm, selection_order_invariant method perm]

theorem other_brand_unchanged (method : Method) (bids : List Bid) (incoming : Bid)
    (brand : Nat) (bid : Bid) (different : incoming.brand ≠ brand) :
    bid ∈ eligible method (incoming :: bids) brand ↔ bid ∈ eligible method bids brand := by
  simp only [eligible_iff, List.mem_cons]
  constructor
  · intro ⟨mem, pass, same, best⟩
    refine ⟨mem.resolve_left (by rintro rfl; exact different same), pass, same, ?_⟩
    exact fun r hr hp hb => best r (.inr hr) hp hb
  · intro ⟨mem, pass, same, best⟩
    refine ⟨.inr mem, pass, same, ?_⟩
    intro r hr hp hb
    rcases hr with rfl | hr
    · exact (different hb).elim
    · exact best r hr hp hb

theorem duplicate_bidder (method : Method) (bids : List Bid) (brand : Nat) (bid : Bid)
    (documented : Bool) (duplicate : ¬ (bids.map Bid.bidder).Nodup) :
    selectBrand method bids brand documented = .duplicateBidder ∧
    bidEffect method bids bid documented = .duplicateBidder := by
  simp [selectBrand, bidEffect, duplicate]

theorem no_candidate (method : Method) (bids : List Bid) (brand : Nat) (documented : Bool)
    (unique : (bids.map Bid.bidder).Nodup) (empty : eligible method bids brand = []) :
    selectBrand method bids brand documented = .noEligibleBid := by
  simp [selectBrand, unique, empty]

theorem unique_candidate (method : Method) (bids : List Bid) (brand : Nat) (documented : Bool)
    (unique : (bids.map Bid.bidder).Nodup) (bid : Bid) (single : eligible method bids brand = [bid]) :
    selectBrand method bids brand documented = .selected bid := by
  simp [selectBrand, unique, single]

theorem tie_procedures (method : Method) (bids : List Bid) (brand : Nat)
    (unique : (bids.map Bid.bidder).Nodup) (x y : Bid) (remaining : List Bid)
    (tied : eligible method bids brand = x :: y :: remaining) :
    selectBrand method bids brand true = .needsTieDecision .perTenderDocuments ∧
    selectBrand method bids brand false = .needsTieDecision .randomDraw := by
  simp [selectBrand, unique, tied]

theorem failed_screening (method : Method) (bids : List Bid) (bid : Bid) (documented : Bool)
    (unique : (bids.map Bid.bidder).Nodup) (failed : bid ∉ bids ∨ passed bid = false) :
    bidEffect method bids bid documented = .outsideScreenedRoster := by
  rcases failed with h | h <;> simp [bidEffect, unique, h]

theorem losing_bid_effects (bids : List Bid) (bid : Bid) (documented : Bool)
    (unique : (bids.map Bid.bidder).Nodup) (listed : bid ∈ bids) (screening : passed bid = true) :
    (bidEffect .lowestEvaluatedPrice bids bid documented = .invalidBySameBrandRule ↔
      bid ∉ eligible .lowestEvaluatedPrice bids bid.brand) ∧
    (bidEffect .comprehensiveScoring bids bid documented = .excludedFromRecommendation ↔
      bid ∉ eligible .comprehensiveScoring bids bid.brand) := by
  simp [bidEffect, unique, listed, screening]
  constructor <;> split <;> simp_all <;> split <;> simp_all

theorem selected_effects (bids : List Bid) (bid : Bid) (documented : Bool)
    (unique : (bids.map Bid.bidder).Nodup) (listed : bid ∈ bids) (screening : passed bid = true) :
    (eligible .lowestEvaluatedPrice bids bid.brand = [bid] →
      bidEffect .lowestEvaluatedPrice bids bid documented = .participatesInEvaluation) ∧
    (eligible .comprehensiveScoring bids bid.brand = [bid] →
      bidEffect .comprehensiveScoring bids bid documented = .eligibleForRecommendation) := by
  constructor <;> intro single <;>
    simp [bidEffect, unique, listed, screening, selectBrand, single]

private def a : Bid := ⟨1, 7, true, true, 9000, 85⟩
private def b : Bid := ⟨2, 7, true, true, 10000, 92⟩
private def c : Bid := ⟨3, 8, true, true, 11000, 80⟩

theorem same_brand_examples :
    bidEffect .lowestEvaluatedPrice [a, b, c] a false = .participatesInEvaluation ∧
    bidEffect .lowestEvaluatedPrice [a, b, c] b false = .invalidBySameBrandRule ∧
    bidEffect .comprehensiveScoring [a, b, c] b false = .eligibleForRecommendation ∧
    bidEffect .comprehensiveScoring [a, b, c] a false = .excludedFromRecommendation ∧
    bidEffect .lowestEvaluatedPrice [a, b, c] c false = .participatesInEvaluation ∧
    bidEffect .comprehensiveScoring [a, b, c] c false = .eligibleForRecommendation ∧
    (selectBrand .lowestEvaluatedPrice [a, { b with priceFen := 9000 }] 7 false =
      .needsTieDecision .randomDraw) ∧
    (selectBrand .comprehensiveScoring [{ a with scoreUnits := 92 }, b] 7 true =
      .needsTieDecision .perTenderDocuments) ∧
    selectBrand .lowestEvaluatedPrice [a, a] 7 true = .duplicateBidder := by decide

def demoOutput : IO Unit := do
  let effect := fun method bid => bidEffect method [a, b, c] bid false
  IO.println s!"财政部令第87号第31条，同品牌甲乙：最低评标价法 {repr (effect .lowestEvaluatedPrice a, effect .lowestEvaluatedPrice b)}"
  IO.println s!"    综合评分法 {repr (effect .comprehensiveScoring a, effect .comprehensiveScoring b)}"

end CnLaw.Semantics.ProcurementSameBrand
