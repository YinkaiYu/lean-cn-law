import CnLaw.Semantics.Economic.Taxation.VatFilingBaseline
import CnLaw.Semantics.Economic.Taxation.VatGrossNet

/-!
PRC VAT Law arts. 18, 38 and Implementing Regulations art. 17 (from 2026-01-01):
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
https://szs.mof.gov.cn/zhengcefabu/202512/t20251230_3980881.htm

One positive, tax-exclusive foreign-currency sale; ordinary domestic general method only.
Use the independently established date the sales amount arose, not a date inferred from
tax liability or filing. Only the Gregorian date check is reused from VatFilingBaseline.

Continuing election only: the same taxpayer's unchanged choice of day basis through
the sale must be independently confirmed, including compliance with the 12-month
restriction. The quote value is not frozen. No election changes (even after expiry),
expiry computation, holiday interpolation, rounding or return-form posting here.
A refusal means no result in this slice, not that the transaction is unlawful.
-/
namespace CnLaw.Semantics.VatForeignCurrency

open CnLaw.Semantics.VatFilingBaseline (Date eligible)
open CnLaw.Semantics.VatGrossNet (PriceBasis Split)
open CnLaw.Semantics.VatRateEdges (Rate)

/-- Illustrative currency set. All other currencies, CNY and unresolved codes are outside. -/
inductive Currency | usd | eur | jpy | unsupported deriving DecidableEq, Repr
inductive Method | saleDay | monthFirst | unknown deriving DecidableEq, Repr

/-- Taxpayer keys are positive local identifiers. The verified single-currency amount is
    amount / unitsPerMajor major units (e.g. 10000 / 100 USD or 10000 / 1 JPY).
    The scale is an exact representation, not a presumed number of minor units. -/
structure Sale where
  taxpayer : Nat
  date : Date
  dateConfirmed : Bool
  ordinaryDomesticGeneralConfirmed : Bool
  basis : PriceBasis
  currency : Currency
  amount : Nat
  unitsPerMajor : Nat
  deriving DecidableEq, Repr

structure Election where
  taxpayer : Nat
  method : Method
  unchangedHistoryConfirmed : Bool
  deriving DecidableEq, Repr

/-- Confirmed effective RMB central parity, normalized to numerator / denominator
    yuan per ONE major foreign unit. Effective date need not be publication date.
    Missing, unverified or unnormalized quotations must not be marked confirmed. -/
structure Quote where
  currency : Currency
  effectiveOn : Date
  centralParityConfirmed : Bool
  numerator : Nat
  denominator : Nat
  deriving DecidableEq, Repr

structure Input where
  sale : Sale
  election : Election
  method : Method
  quote : Quote
  deriving DecidableEq, Repr

def anchor? (m : Method) (d : Date) : Option Date :=
  match m with
  | .saleDay => some d
  | .monthFirst => some ⟨d.year, d.month, 1⟩
  | .unknown => none

/-- Independently check scope, continuing election, quotation and arithmetic inputs. -/
def Admissible (i : Input) : Prop :=
  (i.sale.dateConfirmed = true ∧ eligible i.sale.date = true ∧
    i.sale.ordinaryDomesticGeneralConfirmed = true ∧ i.sale.basis = .exclusive) ∧
  (0 < i.sale.taxpayer ∧ i.sale.taxpayer = i.election.taxpayer ∧
    i.election.unchangedHistoryConfirmed = true ∧ i.method = i.election.method) ∧
  (i.sale.currency ≠ .unsupported ∧ i.sale.currency = i.quote.currency ∧
    i.quote.centralParityConfirmed = true ∧
    anchor? i.method i.sale.date = some i.quote.effectiveOn) ∧
  (0 < i.sale.amount ∧ 0 < i.quote.numerator ∧
    0 < i.sale.unitsPerMajor ∧ 0 < i.quote.denominator)

instance (i : Input) : Decidable (Admissible i) := by unfold Admissible; infer_instance

/-- Numerator and denominator of the unrounded sales amount in RMB fen. -/
def scaled (i : Input) := i.sale.amount * i.quote.numerator * 100
def divisor (i : Input) := i.sale.unitsPerMajor * i.quote.denominator

def convert? (i : Input) : Option Nat :=
  if Admissible i then
    let n := scaled i / divisor i
    if n * divisor i = scaled i then some n else none
  else none

/-- The caller supplies the independently established ordinary rate. Conversion is
    exact before VAT calculation; the latter may independently fail on fractional fen. -/
def split? (i : Input) (r : Rate) : Option Split :=
  (convert? i).bind (VatGrossNet.split? r .exclusive)

private theorem divisor_pos {i : Input} (h : Admissible i) : 0 < divisor i := by
  obtain ⟨_, _, _, _, _, hs, hd⟩ := h
  exact Nat.mul_pos hs hd

theorem convert_iff (i : Input) (n : Nat) :
    convert? i = some n ↔ Admissible i ∧ n * divisor i = scaled i := by
  unfold convert?
  constructor
  · split
    · rename_i hi
      dsimp only
      split
      · rename_i he
        intro h
        exact ⟨hi, Option.some.inj h ▸ he⟩
      · simp
    · simp
  · rintro ⟨hi, he⟩
    rw [ite_eq_left hi, ← he, Nat.mul_div_cancel n (divisor_pos hi)]
    simp

theorem unique {i : Input} {n k : Nat} (h : Admissible i)
    (hn : n * divisor i = scaled i) (hk : k * divisor i = scaled i) : n = k :=
  Nat.mul_right_cancel (divisor_pos h) (hn.trans hk.symm)

theorem rejects_iff (i : Input) :
    convert? i = none ↔ ¬ ∃ n, Admissible i ∧ n * divisor i = scaled i := by
  simp only [← convert_iff]
  cases convert? i <;> simp

theorem change_refused (i : Input) (h : i.method ≠ i.election.method) :
    convert? i = none := by
  apply (rejects_iff i).2
  rintro ⟨_, ⟨_, ⟨_, _, _, hm⟩, _, _⟩, _⟩
  exact h hm

theorem anchor_refused (i : Input) (h : anchor? i.method i.sale.date ≠ some i.quote.effectiveOn) :
    convert? i = none := by
  apply (rejects_iff i).2
  rintro ⟨_, ⟨_, _, ⟨_, _, _, ha⟩, _⟩, _⟩
  exact h ha

theorem split_iff (i : Input) (r : Rate) (s : Split) :
    split? i r = some s ↔
      (Admissible i ∧ s.netFen * divisor i = scaled i) ∧ VatGrossNet.Exact r.pct s := by
  rw [← convert_iff, split?, Option.bind_eq_some_iff]
  simp only [VatGrossNet.split?, VatGrossNet.split_spec, VatGrossNet.Matches]
  constructor
  · rintro ⟨_, hn, rfl, he⟩
    exact ⟨hn, he⟩
  · rintro ⟨hn, he⟩
    exact ⟨s.netFen, hn, rfl, he⟩

-- Synthetic separate elections; not two freely interchangeable prices for one taxpayer.
private def usd : Input :=
  ⟨⟨101,⟨2026,12,8⟩,true,true,.exclusive,.usd,10000,100⟩,
   ⟨101,.saleDay,true⟩,.saleDay,⟨.usd,⟨2026,12,8⟩,true,720,100⟩⟩
private def monthly : Input :=
  ⟨⟨202,⟨2026,12,8⟩,true,true,.exclusive,.usd,10000,100⟩,
   ⟨202,.monthFirst,true⟩,.monthFirst,⟨.usd,⟨2026,12,1⟩,true,710,100⟩⟩
example : split? usd .six = some ⟨72000,4320,76320⟩ := by decide
example : split? monthly .six = some ⟨71000,4260,75260⟩ := by decide
example : split? usd .nine = some ⟨72000,6480,78480⟩ := by decide
example : split? usd .thirteen = some ⟨72000,9360,81360⟩ := by decide

-- Published direct quote (100 JPY = CNY 4.1921); the sale and eligibility facts are fictional.
-- https://guangdong.chinatax.gov.cn/gdsw/lvxx/2026-12/01/content_c24170ef32ba464cb30917566bfb538c.shtml
private def yen : Input :=
  ⟨⟨303,⟨2026,12,1⟩,true,true,.exclusive,.jpy,500000,1⟩,
   ⟨303,.monthFirst,true⟩,.monthFirst,⟨.jpy,⟨2026,12,1⟩,true,41921,1000000⟩⟩
example : convert? yen = some 2096050 := by decide
example : split? yen .six = some ⟨2096050,125763,2221813⟩ := by decide
-- Even on day 1 (same quote/date) the selected method cannot contradict the election.
example : convert? {yen with method := .saleDay} = none := by decide
example : convert? {yen with election := ⟨303,.saleDay,true⟩, method := .saleDay} =
    some 2096050 := by decide
example : convert? {yen with quote := {yen.quote with centralParityConfirmed := false}} =
    none := by decide

-- Synthetic month anchored on Sunday, 2026-03-01. No inference from publication days.
private def march (d : Date) (ok : Bool) : Input :=
  {monthly with sale := {monthly.sale with date := ⟨2026,3,12⟩},
                quote := ⟨.usd,d,ok,71,10⟩}
example : convert? (march ⟨2026,2,27⟩ true) = none := by decide
example : convert? (march ⟨2026,3,2⟩ true) = none := by decide
example : convert? (march ⟨2026,3,1⟩ false) = none := by decide
example : convert? (march ⟨2026,3,1⟩ true) = some 71000 := by decide
example : convert? (march ⟨2027,3,1⟩ true) = none := by decide

-- Two different non-integral failure sites. A failed split never means zero tax.
private def cents (c : Nat) : Input :=
  {usd with sale := {usd.sale with amount := c}}
example : convert? (cents 1) = none := by decide
example : split? (cents 1) .six = none := by decide
example : convert? (cents 5) = some 36 := by decide
example : split? (cents 5) .six = none := by decide

-- Reject invalid dates even if the quote has that same date.
private def atDate (d : Date) : Input :=
  {usd with sale := {usd.sale with date := d}, quote := {usd.quote with effectiveOn := d}}
example : convert? (atDate ⟨2025,12,31⟩) = none := by decide
example : convert? (atDate ⟨2028,2,29⟩) = some 72000 := by decide
example : convert? (atDate ⟨2100,2,29⟩) = none := by decide
example : convert? (atDate ⟨2026,4,31⟩) = none := by decide
example : convert? {monthly with sale := {monthly.sale with date := ⟨2026,12,32⟩}} =
    none := by decide
example : convert? {usd with quote := monthly.quote} = none := by decide
example : convert? {monthly with quote := usd.quote} = none := by decide

-- Documentary and arithmetic boundaries.
example : convert? {usd with sale := {usd.sale with dateConfirmed := false}} = none := by decide
example : convert? {usd with sale := {usd.sale with ordinaryDomesticGeneralConfirmed := false}} =
    none := by decide
example : convert? {usd with sale := {usd.sale with basis := .unknown}} = none := by decide
example : convert? {usd with sale := {usd.sale with basis := .inclusive}} = none := by decide
example : convert? {usd with election := ⟨909,.saleDay,true⟩} = none := by decide
example : convert? {usd with election := ⟨101,.saleDay,false⟩} = none := by decide
example : convert? {usd with election := ⟨101,.unknown,true⟩, method := .unknown} = none := by decide
example : convert? {usd with quote := {usd.quote with currency := .eur}} = none := by decide
example : convert? {usd with sale := {usd.sale with currency := .unsupported},
                              quote := {usd.quote with currency := .unsupported}} = none := by decide
example : convert? {usd with sale := {usd.sale with unitsPerMajor := 0}} = none := by decide
example : convert? {usd with quote := {usd.quote with numerator := 0}} = none := by decide
example : convert? {usd with quote := {usd.quote with denominator := 0}} = none := by decide
example : convert? (cents 0) = none := by decide
example : convert? {usd with sale := {usd.sale with taxpayer := 0}, election := ⟨0,.saleDay,true⟩} =
    none := by decide
example : convert? {yen with sale := {yen.sale with amount := 50000000, unitsPerMajor := 100}} =
    some 2096050 := by decide
-- The evidence flag is false if a per-100 quote has not yet been normalized.
example : convert? {yen with quote := ⟨.jpy,⟨2026,12,1⟩,false,41921,10000⟩} =
    none := by decide
-- Not even a sale years after 2026 supplies its own evidence of a compliant election history.
example : convert? {(atDate ⟨2029,12,4⟩) with election := ⟨101,.saleDay,false⟩} =
    none := by decide

end CnLaw.Semantics.VatForeignCurrency
