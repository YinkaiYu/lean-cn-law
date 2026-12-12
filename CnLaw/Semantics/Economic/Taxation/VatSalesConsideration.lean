import Std

namespace CnLaw.Semantics.VatSalesConsideration

/- VAT Act art. 17 and Implementing Regulation art. 15, effective 2026-01-01.
   One ordinary taxable transaction, one seller, one method. Use an independently
   reconciled manifest of disjoint economic components (not document numbers).
   Values are positive RMB fen, already separated into VAT-exclusive benefits,
   VAT and collections for others; never feed a gross line plus its split.
   The model checks evidence flags, not the underlying documents or valuation. -/

inductive Method | general | simplified deriving DecidableEq, Repr

/-- Each constructor requires independent confirmation of the exact category.
    The final category additionally requires an invoice in that principal's name. -/
inductive Collection where
  | governmentFund | administrativeOrInstitutionalFee
  | consumptionTaxOnCommissionedProcessingOfTaxableGoods
  | vehiclePurchaseTax | vehicleAndVesselTax
  | forPrincipal (invoiceInPrincipalName : Option Bool)
  deriving DecidableEq, Repr

def Collection.invoiceOK : Collection → Bool
  | .forPrincipal proof => proof == some true
  | _ => true

inductive Role where
  | moneyNet (related : Option Bool)
  | nonmoneyNet (related valuationVerified : Option Bool)
  | separateVat (method : Method)
  | collected (kind : Collection) (onBehalf : Option Bool)
  | unresolved
  deriving DecidableEq, Repr

/-- Classification includes verified net basis or separately calculated VAT,
    as applicable, and linkage to the same transaction. Unknown is not false. -/
structure Line where
  key : Nat
  fen : Option Nat
  classificationVerified : Option Bool
  role : Role

def Role.accepts (m : Method) : Role → Bool
  | .moneyNet related => related == some true
  | .nonmoneyNet related valued => related == some true && valued == some true
  | .separateVat basis => decide (basis = m)
  | .collected kind behalf => behalf == some true && kind.invoiceOK
  | .unresolved => false

def valid (m : Method) (l : Line) : Bool :=
  l.classificationVerified == some true && 0 < l.fen.getD 0 && l.role.accepts m

/-- Arithmetic projections only. Missing values cannot pass the admission gate. -/
def amount (l : Line) := l.fen.getD 0

def included (l : Line) : Nat :=
  match l.role with
  | .moneyNet _ | .nonmoneyNet _ _ => amount l
  | _ => 0

def excluded (l : Line) : Nat :=
  match l.role with
  | .separateVat _ | .collected _ _ => amount l
  | _ => 0

structure Review where
  /-- Current law applies; ordinary scope, independent controls and completeness
      confirmed. No unresolved valuation, adjustment, FX or special policy. -/
  scopeVerified : Option Bool
  method : Method
  manifest : List Nat
  controlFen : Nat
  lines : List Line

def keys (r : Review) := r.lines.map Line.key
/-- Ungated projection for the specification only; call assess for a result. -/
def rawSales (r : Review) := (r.lines.map included).sum

def Ready (r : Review) : Prop :=
  r.scopeVerified = some true ∧ (keys r).Nodup ∧ (keys r).Perm r.manifest ∧
  r.lines.all (valid r.method) = true ∧ (r.lines.map amount).sum = r.controlFen ∧
  0 < rawSales r

instance (r : Review) : Decidable (Ready r) := by unfold Ready; infer_instance

/-- A refusal is neither a zero sales figure nor a ruling on taxability. -/
def assess (r : Review) : Option Nat :=
  if Ready r then some (rawSales r) else none

theorem assess_iff (r : Review) (n : Nat) :
    assess r = some n ↔ Ready r ∧ rawSales r = n := by
  unfold assess
  split <;> simp_all

theorem refused_iff (r : Review) : assess r = none ↔ ¬ Ready r := by
  simp [assess]

theorem manifest_exact {r : Review} {n : Nat} (h : assess r = some n) :
    (keys r).Nodup ∧ (keys r).Perm r.manifest ∧ r.manifest.Nodup := by
  obtain ⟨⟨_, unique, perm, _⟩, _⟩ := (assess_iff r n).mp h
  exact ⟨unique, perm, perm.nodup_iff.mp unique⟩

theorem line_verified {r : Review} {n : Nat} (h : assess r = some n)
    {l : Line} (hl : l ∈ r.lines) :
    l.classificationVerified = some true ∧ 0 < amount l ∧ l.role.accepts r.method = true := by
  have hv := List.all_eq_true.mp ((assess_iff r n).mp h).1.2.2.2.1 l hl
  simpa [valid, amount, and_assoc] using hv

theorem collection_iff (m : Method) (c : Collection) (b : Option Bool) :
    (Role.collected c b).accepts m = true ↔ b = some true ∧ c.invoiceOK = true := by
  simp [Role.accepts]

theorem principal_iff (m : Method) (i b : Option Bool) :
    (Role.collected (.forPrincipal i) b).accepts m = true ↔
      b = some true ∧ i = some true := by
  simp [Role.accepts, Collection.invoiceOK]

theorem nonmoney_iff (m : Method) (related valued : Option Bool) :
    (Role.nonmoneyNet related valued).accepts m = true ↔
      related = some true ∧ valued = some true := by
  simp [Role.accepts]

theorem vat_method_iff (m basis : Method) :
    (Role.separateVat basis).accepts m = true ↔ basis = m := by
  simp [Role.accepts]

theorem known_positive {r : Review} {n : Nat} (h : assess r = some n)
    {l : Line} (hl : l ∈ r.lines) : ∃ v, l.fen = some v ∧ 0 < v := by
  have hp := (line_verified h hl).2.1
  cases he : l.fen <;> simp [amount, he] at hp ⊢
  exact hp

private theorem partition (m : Method) (ls : List Line) (h : ls.all (valid m) = true) :
    (ls.map included).sum + (ls.map excluded).sum = (ls.map amount).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have one : included l + excluded l = amount l := by
      cases he : l.role <;> simp [included, excluded, he]
      simp [valid, he, Role.accepts] at h
    specialize ih h.2
    simp only [List.map_cons, List.sum_cons]
    omega

theorem reconciled {r : Review} {n : Nat} (h : assess r = some n) :
    0 < n ∧ n + (r.lines.map excluded).sum = r.controlFen := by
  obtain ⟨⟨_, _, _, checked, total, pos⟩, rfl⟩ := (assess_iff r n).mp h
  exact ⟨pos, (partition r.method r.lines checked).trans total⟩

private def money : Line := ⟨1, some 8000, some true, .moneyNet (some true)⟩
private def benefit : Line :=
  ⟨2, some 2000, some true, .nonmoneyNet (some true) (some true)⟩
private def vat : Line := ⟨3, some 600, some true, .separateVat .general⟩
private def fee : Line :=
  ⟨4, some 400, some true, .collected (.forPrincipal (some true)) (some true)⟩
private def sample : Review :=
  ⟨some true, .general, [1, 2, 3, 4], 11000, [money, benefit, vat, fee]⟩

example : assess sample = some 10000 := by decide
example : assess {sample with lines := [fee, vat, benefit, money]} = some 10000 := by decide
example : assess {sample with lines := [money, benefit, vat,
    {fee with role := .collected (.forPrincipal none) (some true)}]} = none := by decide
example : assess {sample with lines := [money, benefit, vat,
    {fee with role := .collected .vehiclePurchaseTax (some false)}]} = none := by decide
example : assess {sample with lines := [money, benefit, vat,
    {fee with classificationVerified := none}]} = none := by decide
example : assess {sample with lines := [money,
    {benefit with role := .nonmoneyNet (some true) none}, vat, fee]} = none := by decide
example : assess {sample with lines := [{money with fen := none}, benefit, vat, fee], controlFen := 3000} = none := by decide
example : assess {sample with manifest := [1, 2, 3, 4, 4], controlFen := 11400, lines := [money, benefit, vat, fee, fee]} = none := by decide
example : assess {sample with lines := [money, benefit, vat], controlFen := 10600} = none := by decide
example : assess {sample with controlFen := 10999} = none := by decide
example : assess {sample with method := .simplified} = none := by decide
example : assess ⟨some true, .simplified, [1, 3], 8240,
    [money, {vat with fen := some 240, role := .separateVat .simplified}]⟩ =
    some 8000 := by decide
example : assess {sample with scopeVerified := none} = none := by decide
example : assess ⟨some true, .general, [4], 400, [fee]⟩ = none := by decide

end CnLaw.Semantics.VatSalesConsideration
