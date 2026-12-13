module

public import Erdos272.Counting.N950.MarginCredit
public import Erdos272.Certificates.N1160.TwinCharge

@[expose] public section
namespace JSP233.MarginCharge
open MarginWindow (credit spent cost improved)
open PrimitiveWindow (earned pay)
open APClasses88404 StarCompletion SourceBridge208 FirstSparseCut20258 IntrinsicTriples208
open PopulationFees20258 PopulationTariff20258
open scoped Classical BigOperators
set_option autoImplicit false

open RowWindow (Row)
open CrowdedMass (Caps bonus)

def unit (n r : ℕ) : Row → ℕ
  | .mark .. => 0
  | .pin _ k w => w*(n+bonus k r)

def rate (rs : List Row) (n r : ℕ) := (rs.map (unit n r)).sum

def safe : Row → Bool
  | .mark a k _ => decide (k≤8 ∧ 1≤a)
  | .pin t k _ => decide (t≤549 ∧ DescentPrice.Kind k)

theorem valid {rs : List Row} (h : rs.all safe=true) : rs.all Row.valid=true := by
  apply List.all_eq_true.mpr
  intro z hz
  have ok := List.all_eq_true.mp h z hz
  cases z with
  | pin a k w =>
    have h : a≤549 ∧ DescentPrice.Kind k := of_decide_eq_true ok
    exact decide_eq_true h.1
  | mark a k w =>
    have : k≤8 ∧ 1≤a := of_decide_eq_true ok
    exact decide_eq_true (show k≤17 by omega)

def multiplier (k : ℕ) : ℕ :=
  if k=1 then 25 else if k=2 then 65 else if k=3 then 100 else 145

def factor (l : ℕ) : Row → ℕ
  | .mark _ k w => credit (l-1-k) k (multiplier k) w
  | .pin .. => 0

def coeff (rs : List Row) (l : ℕ) := (rs.map (factor l)).sum
def slope (rs : List Row) (l : ℕ) := coeff rs l/100

def fixed (n l : ℕ) : Row → ℕ
  | .mark a k w => spent n (l-1-k) k (min 225 (a+k)) (multiplier k) w
  | .pin .. => 0

def amount (rs : List Row) (n l : ℕ) := (rs.map (fixed n l)).sum
def marked (rs : List Row) (n l : ℕ) := (amount rs n l+99)/100

private theorem one {n N l r B : ℕ} {F A : Finset (Finset ℤ)}
    (legal : Legal (Ground N) F) (hi : N≤n) (lo : 10≤l) (sub : A⊆F) (caps : Caps N F r B) (top : ∀ S∈A,S.card≤225)
    (z : Row) (ok : safe z=true) :
    100*(∑ S∈A,earned l (MaxAPSize S) (Defect S) z)+factor l z*(StepAP F 1).card≤fixed n l z+100*(B*unit n r z) := by
  classical
  cases z with
  | pin a k w =>
    let C := A.filter fun S => MaxAPSize S≤a
    have kind : a≤549 ∧ DescentPrice.Kind k := of_decide_eq_true ok
    have cap := caps C ((Finset.filter_subset _ _).trans sub) k kind.2
    simp only [earned,fixed,unit,factor,zero_mul,add_zero,zero_add,←Finset.sum_filter,←Finset.mul_sum]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_left_comm B w]
    exact Nat.mul_le_mul_left w (cap.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hi _)))
  | mark a k w =>
    have limit : k≤8 ∧ 1≤a := of_decide_eq_true ok
    let C := A.filter fun S => MaxAPSize S≤a ∧ Defect S≤k ∧ l≤MaxAPSize S+k
    have inside : C⊆F := (Finset.filter_subset _ _).trans sub
    have law : Legal (Ground n) F := by
      refine ⟨?_,legal.2⟩
      intro S hs x hx
      obtain ⟨left,right⟩ := (mem_ground N x).mp (legal.1 S hs hx)
      exact (mem_ground n x).mpr ⟨left,right.trans (by exact_mod_cast hi)⟩
    have paid := improved (a:=l-1-k) (k:=k) (top:=min 225 (a+k)) law inside (by omega)
      (fun S hs => by have := (Finset.mem_filter.mp hs).2.2.2; omega)
      (fun S hs => by
        obtain ⟨m,short,few,_⟩ := Finset.mem_filter.mp hs
        have h := top S m
        unfold Defect at few
        omega) (fun S hs => (Finset.mem_filter.mp hs).2.2.1)
      (multiplier k)
    simp only [earned,fixed,unit,factor,Nat.mul_zero,Nat.add_zero,←Finset.sum_filter,←Finset.mul_sum]
    exact cost law w paid

private theorem scaled {n N l r B : ℕ} {F A : Finset (Finset ℤ)}
    (legal : Legal (Ground N) F) (hi : N≤n) (lo : 10≤l) (sub : A⊆F) (caps : Caps N F r B) (top : ∀ S∈A,S.card≤225)
    {rs : List Row} (ok : rs.all safe=true) :
    100*(∑ S∈A,pay rs l (MaxAPSize S) (Defect S))+coeff rs l*(StepAP F 1).card≤amount rs n l+100*(B*rate rs n r) := by
  induction rs with
  | nil => simp [pay,amount,coeff,rate]
  | cons z rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨first,rest⟩ := ok
    have more := ih rest
    simp only [pay,amount,coeff,rate,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at more ⊢
    have firstCost := one legal hi lo sub caps top z first
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_add B,Nat.mul_add 100]
    omega

theorem charges {n N l r B : ℕ} {F A : Finset (Finset ℤ)}
    (legal : Legal (Ground N) F) (hi : N≤n) (lo : 10≤l) (sub : A⊆F) (caps : Caps N F r B) (top : ∀ S∈A,S.card≤225)
    {rs : List Row} (ok : rs.all safe=true) :
    (∑ S∈A,pay rs l (MaxAPSize S) (Defect S))+slope rs l*(StepAP F 1).card≤marked rs n l+B*rate rs n r := by
  have q := scaled legal hi lo sub caps top ok
  have cut := Nat.mul_le_mul_right (StepAP F 1).card (Nat.div_mul_le_self (coeff rs l) 100)
  rw [Nat.mul_comm _ 100,Nat.mul_assoc] at cut
  unfold marked slope
  omega


#print axioms charges
end JSP233.MarginCharge
