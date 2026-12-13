module

public import Erdos272.Counting.N1700.FocalMarks
public import Erdos272.Counting.N1600.SpikeMass
public import Erdos272.Certificates.N4500.PrimitivePoint
public import Erdos272.Certificates.N2000.SplitCredit

@[expose] public section
namespace JSP233.SpikeWindow
open SplitWindow (credit spent cost)
open SpikeMass (mass bonus)
open FocalWindow (improved saving)
open PrimitiveWindow (earned pay)
open APClasses88404 StarCompletion SourceBridge208 FirstSparseCut20258 IntrinsicTriples208
open PopulationFees20258 PopulationTariff20258
open scoped Classical BigOperators
set_option autoImplicit false

open RowWindow (Row)

def unit (n r : ℕ) : Row → ℕ
  | .mark .. => 0
  | .pin _ k w => w*(n+bonus k r)

def rate (rs : List Row) (n r : ℕ) := (rs.map (unit n r)).sum

def safe : Row → Bool
  | .mark a k _ => decide (k≤9 ∧ 1≤a)
  | .pin t _ _ => decide (t≤549)

theorem valid {rs : List Row} (h : rs.all safe=true) : rs.all Row.valid=true := by
  apply List.all_eq_true.mpr
  intro z hz
  have ok := List.all_eq_true.mp h z hz
  cases z with
  | pin => exact ok
  | mark a k w =>
    have : k≤9 ∧ 1≤a := of_decide_eq_true ok
    exact decide_eq_true (show k≤17 by omega)

def fixed (n l : ℕ) : Row → ℕ
  | .mark a k w =>
    let u := l-1-k
    spent n u k (100*w) (PopulationFees20258.price (n:=n) (tabulate (n-1) 225)
      (.marks l k (min 225 (a+k)) false) - saving n u k (min 225 (a+k)))
  | .pin .. => 0

def factor (l : ℕ) : Row → ℕ
  | .mark _ k w => credit (l-1-k) k (100*w)
  | .pin .. => 0

def amount (rs : List Row) (n l : ℕ) := (rs.map (fixed n l)).sum
def coeff (rs : List Row) (l : ℕ) := (rs.map (factor l)).sum

private theorem one {n N m l r v : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T V : Finset ℤ}
    (small : N≤1700) (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 11≤l) (up : m≤r) (lowR : 2≤r) (sub : A⊆F) (mem : V∈F) (two : 2≤V.card) (sz : V.card≤v) (top : ∀ S∈A,S.card≤225)
    (z : Row) (ok : safe z=true) :
    100*(∑ S∈A,earned l (MaxAPSize S) (Defect S) z)+factor l z*(StepAP F 1).card≤fixed n l z+100*((v*(r-1)+1)*unit n r z) := by
  classical
  cases z with
  | pin a k w =>
    let C := A.filter fun S => MaxAPSize S≤a
    have cap := mass (A:=C) (k:=k) legal cut ((Finset.filter_subset _ _).trans sub)
      mem two sz up small lowR (fun S hs => (Finset.mem_filter.mp hs).2)
    simp only [earned,fixed,unit,factor,zero_mul,add_zero,zero_add,←Finset.sum_filter,←Finset.mul_sum]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_left_comm (v*(r-1)+1) w]
    exact Nat.mul_le_mul_left w (cap.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hi _)))
  | mark a k w =>
    have limit : k≤9 ∧ 1≤a := of_decide_eq_true ok
    let C := A.filter fun S => MaxAPSize S≤a ∧ Defect S≤k ∧ l≤MaxAPSize S+k
    have inside : C⊆F := (Finset.filter_subset _ _).trans sub
    have law : Legal (Ground n) F := by
      refine ⟨?_,legal.2⟩
      intro S hs x hx
      obtain ⟨left,right⟩ := (mem_ground N x).mp (legal.1 S hs hx)
      exact (mem_ground n x).mpr ⟨left,right.trans (by exact_mod_cast hi)⟩
    have paid := improved (a:=l-1-k) (k:=k) (top:=min 225 (a+k)) law inside (by omega) (by omega)
      (fun S hs => by have := (Finset.mem_filter.mp hs).2.2.2; omega)
      (fun S hs => by
        obtain ⟨m,short,few,_⟩ := Finset.mem_filter.mp hs
        have h := top S m
        unfold Defect at few
        omega) (fun S hs => (Finset.mem_filter.mp hs).2.2.1)
    have eq := bill_eq (n:=n) (tabulate (n-1) 225) [(.marks l k (min 225 (a+k)) false,1)]
    simp only [PopulationFees20258.bill,PopulationTariff20258.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,one_mul,Test.cost,Bool.false_eq_true,ite_false] at eq
    simp only [earned,fixed,unit,factor,Nat.mul_zero,Nat.add_zero,←Finset.sum_filter,←Finset.mul_sum,eq]
    rw [←Nat.mul_assoc 100]
    exact cost law (100*w) paid

private theorem scaled {n N m l r v : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T V : Finset ℤ}
    (small : N≤1700) (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 11≤l) (up : m≤r) (lowR : 2≤r) (sub : A⊆F) (mem : V∈F) (two : 2≤V.card) (sz : V.card≤v) (top : ∀ S∈A,S.card≤225)
    {rs : List Row} (ok : rs.all safe=true) :
    100*(∑ S∈A,pay rs l (MaxAPSize S) (Defect S))+coeff rs l*(StepAP F 1).card≤amount rs n l+100*((v*(r-1)+1)*rate rs n r) := by
  induction rs with
  | nil => simp [pay,amount,coeff,rate]
  | cons z rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨first,rest⟩ := ok
    have more := ih rest
    simp only [pay,amount,coeff,rate,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at more ⊢
    have firstCost := one small legal cut hi lo up lowR sub mem two sz top z first
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_add (v*(r-1)+1),Nat.mul_add 100]
    omega

/-- Round only after combining the contributions of all rows. -/
def marked (rs : List Row) (n l : ℕ) := (amount rs n l+99)/100
def slope (rs : List Row) (l : ℕ) := coeff rs l/100

theorem pay_bound {n N m l r v : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T V : Finset ℤ}
    (small : N≤1700) (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 11≤l) (up : m≤r) (lowR : 2≤r) (sub : A⊆F) (mem : V∈F) (two : 2≤V.card) (sz : V.card≤v) (top : ∀ S∈A,S.card≤225)
    {rs : List Row} (ok : rs.all safe=true) :
    (∑ S∈A,pay rs l (MaxAPSize S) (Defect S))+slope rs l*(StepAP F 1).card≤marked rs n l+(v*(r-1)+1)*rate rs n r := by
  have q := scaled small legal cut hi lo up lowR sub mem two sz top ok
  have cut := Nat.mul_le_mul_right (StepAP F 1).card (Nat.div_mul_le_self (coeff rs l) 100)
  rw [Nat.mul_comm _ 100,Nat.mul_assoc] at cut
  unfold marked slope
  omega

#print axioms pay_bound
end JSP233.SpikeWindow
