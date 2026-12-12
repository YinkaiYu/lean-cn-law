import Init

namespace CnLaw.Semantics.AntimonopolyFines

inductive Sales where
  | amountFen (value : Nat)
  | noSales
  | hardToCalculate
  | unknown
  deriving DecidableEq, Repr

inductive Ground where
  | agreementImplemented
  | agreementNotImplemented
  | abuse
  | concentrationWithActualOrPossibleEffect
  | concentrationWithoutEffect
  | obstructionByUnit
  deriving DecidableEq, Repr

open Sales Ground

def capHundredthsFen (ground : Ground) (sales : Sales) : Option Nat :=
  match ground, sales with
  | agreementNotImplemented, _ => some (3000000 * 100 * 100)
  | concentrationWithoutEffect, _ => some (5000000 * 100 * 100)
  | agreementImplemented, noSales
  | obstructionByUnit, noSales
  | obstructionByUnit, hardToCalculate => some (5000000 * 100 * 100)
  | _, amountFen 0 => none
  | obstructionByUnit, amountFen value => some value
  | _, amountFen value => some (10 * value)
  | _, _ => none

theorem unresolved_iff (ground : Ground) (sales : Sales) :
    capHundredthsFen ground sales = none ↔
      ground ≠ agreementNotImplemented ∧ ground ≠ concentrationWithoutEffect ∧
      (sales = unknown ∨ sales = amountFen 0 ∨
       (sales = hardToCalculate ∧ ground ≠ obstructionByUnit) ∨
       (sales = noSales ∧ (ground = abuse ∨ ground = concentrationWithActualOrPossibleEffect))) := by
  cases ground <;> cases sales <;> simp [capHundredthsFen] <;> split <;> simp_all

theorem resolved_positive (ground : Ground) (sales : Sales) (cap : Nat)
    (resolved : capHundredthsFen ground sales = some cap) : 0 < cap := by
  cases ground <;> cases sales <;> simp [capHundredthsFen] at resolved <;>
    first | omega | split at resolved <;> simp_all <;> omega

theorem art57_no_inferred_zero : capHundredthsFen abuse noSales = none ∧
    capHundredthsFen abuse unknown = none ∧ capHundredthsFen abuse hardToCalculate = none := by
  decide

theorem fallback_distinction :
    capHundredthsFen agreementImplemented noSales = some 50000000000 ∧
    capHundredthsFen agreementImplemented hardToCalculate = none ∧
    capHundredthsFen obstructionByUnit hardToCalculate = some 50000000000 ∧
    capHundredthsFen obstructionByUnit unknown = none := by decide

inductive Comparison where
  | art56
  | art58
  | art62
  deriving DecidableEq, Repr

open Comparison

def proportionalGround : Comparison → Ground
  | art56 => agreementImplemented
  | art58 => concentrationWithActualOrPossibleEffect
  | art62 => obstructionByUnit

def referenceCap : Comparison → Option Nat
  | art56 => capHundredthsFen agreementNotImplemented unknown
  | art58 => capHundredthsFen concentrationWithoutEffect unknown
  | art62 => capHundredthsFen obstructionByUnit noSales

def compareCaps (kind : Comparison) (sales : Sales) : Option Ordering := do
  let proportional ← capHundredthsFen (proportionalGround kind) sales
  let reference ← referenceCap kind
  return compare proportional reference

def crossingFen : Comparison → Nat
  | art56 => 30000000 * 100
  | art58 => 50000000 * 100
  | art62 => 500000000 * 100

theorem crossing_order (kind : Comparison) (salesFen : Nat) (positive : 0 < salesFen) :
    compareCaps kind (amountFen salesFen) = some (compare salesFen (crossingFen kind)) := by
  cases salesFen with
  | zero => omega
  | succ value =>
    cases kind <;> simp [compareCaps, proportionalGround, referenceCap, capHundredthsFen,
      crossingFen, compare, compareOfLessAndEq] <;> (repeat' split) <;> first | rfl | omega

theorem art56_no_sales_crossing (salesFen : Nat) (positive : 0 < salesFen) :
    (do
      let cap ← capHundredthsFen agreementImplemented (amountFen salesFen)
      let fallback ← capHundredthsFen agreementImplemented noSales
      return compare cap fallback) = some (compare salesFen 5000000000) := by
  cases salesFen with
  | zero => omega
  | succ value => exact crossing_order art58 (value + 1) positive

theorem unresolved_comparison (kind : Comparison) (sales : Sales) :
    compareCaps kind sales = none ↔ capHundredthsFen (proportionalGround kind) sales = none := by
  unfold compareCaps
  cases capHundredthsFen (proportionalGround kind) sales <;> cases kind <;> simp [referenceCap, capHundredthsFen]

theorem crossing_cent_neighbors (kind : Comparison) :
    compareCaps kind (amountFen (crossingFen kind - 1)) = some .lt ∧
    compareCaps kind (amountFen (crossingFen kind)) = some .eq ∧
    compareCaps kind (amountFen (crossingFen kind + 1)) = some .gt := by
  cases kind <;> decide

theorem first_cent : capHundredthsFen agreementImplemented (amountFen 1) = some 10 ∧
    capHundredthsFen abuse (amountFen 1) = some 10 ∧
    capHundredthsFen concentrationWithActualOrPossibleEffect (amountFen 1) = some 10 ∧
    capHundredthsFen obstructionByUnit (amountFen 1) = some 1 := by decide

theorem opposite_rankings_iff (salesFen : Nat) (positive : 0 < salesFen) :
    (compareCaps art56 (amountFen salesFen) = some .gt ∧
     compareCaps art58 (amountFen salesFen) = some .lt) ↔
      3000000000 < salesFen ∧ salesFen < 5000000000 := by
  rw [crossing_order art56 salesFen positive, crossing_order art58 salesFen positive]
  simp only [Option.some.injEq, Nat.compare_eq_gt, Nat.compare_eq_lt]
  rfl

def cappedConcentration (possibleEffect : Bool) (sales : Sales) (beforeCapFen : Nat) : Option Nat := do
  let ground := if possibleEffect then concentrationWithActualOrPossibleEffect else concentrationWithoutEffect
  let upper ← capHundredthsFen ground sales
  return min (100 * beforeCapFen) upper

theorem concentration_unresolved (possibleEffect : Bool) (sales : Sales) (beforeCapFen : Nat) :
    cappedConcentration possibleEffect sales beforeCapFen = none ↔
      possibleEffect = true ∧ ¬ ∃ value, sales = amountFen (value + 1) := by
  cases possibleEffect <;> cases sales <;> simp [cappedConcentration, capHundredthsFen]
  rename_i value
  cases value <;> simp

theorem same_input_reversal_iff (salesFen beforeCapFen : Nat) (positive : 0 < salesFen) :
    (∃ withEffect withoutEffect,
      cappedConcentration true (amountFen salesFen) beforeCapFen = some withEffect ∧
      cappedConcentration false (amountFen salesFen) beforeCapFen = some withoutEffect ∧
      withEffect < withoutEffect) ↔
    salesFen < 5000000000 ∧ salesFen < 10 * beforeCapFen := by
  cases salesFen with
  | zero => omega
  | succ value =>
    simp [cappedConcentration, capHundredthsFen]
    omega

inductive RateBand where
  | implementedAgreement
  | abuseOfDominance
  deriving DecidableEq, Repr

def bandGround : RateBand → Ground
  | .implementedAgreement => agreementImplemented
  | .abuseOfDominance => abuse

def wholeFenFits (band : RateBand) (salesFen fineFen : Nat) : Prop :=
  ∃ upper, capHundredthsFen (bandGround band) (amountFen salesFen) = some upper ∧
    salesFen ≤ 100 * fineFen ∧ 100 * fineFen ≤ upper

theorem whole_fen_exists_iff (band : RateBand) (salesFen : Nat) :
    (∃ fineFen, wholeFenFits band salesFen fineFen) ↔ 10 ≤ salesFen := by
  cases salesFen with
  | zero => cases band <;> simp [wholeFenFits, bandGround, capHundredthsFen]
  | succ value =>
    have bound : capHundredthsFen (bandGround band) (amountFen (value + 1)) = some (10 * (value + 1)) := by
      cases band <;> rfl
    simp only [wholeFenFits, bound, Option.some.injEq]
    constructor
    · rintro ⟨fine, upper, equal, lowerBound, upperBound⟩
      omega
    · intro enough
      exact ⟨(value + 1) / 10, 10 * (value + 1), rfl, by omega, by omega⟩

theorem art62_five_hundred_fold :
    capHundredthsFen obstructionByUnit (amountFen 100000000) = some 100000000 ∧
    capHundredthsFen obstructionByUnit noSales = some (500 * 100000000) := by decide

def demoOutput : IO Unit := do
  for kind in [art56, art58, art62] do
    let sales := amountFen 1000000000
    IO.println s!"反垄断法 {repr kind}：上年销售额 1000 万元，普通罚款上限（百分之一分）{repr (capHundredthsFen (proportionalGround kind) sales)}，对照上限 {repr (referenceCap kind)}"

end CnLaw.Semantics.AntimonopolyFines
