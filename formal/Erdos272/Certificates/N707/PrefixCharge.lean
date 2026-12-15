module

public import Erdos272.Certificates.N750.SpanCredit
public import Erdos272.Certificates.N712.GapCoreBands

@[expose] public section
namespace JSP233.PrefixCharge
open SpanWindow (spent cost improved credit)
open PrimitiveWindow (earned pay)
open APClasses88404 StarCompletion SourceBridge208 FirstSparseCut20258 IntrinsicTriples208
open PopulationFees20258 PopulationTariff20258
open scoped Classical BigOperators
set_option autoImplicit false

open RowWindow (Row)
open FlankCharge (factor multiplier fixed amount coeff)
def safe : Row → Bool
  | .mark a k _ => decide (k≤7 ∧ 1≤a)
  | .pin t k _ => decide (t≤549 ∧ k=5)

theorem valid {rs : List Row} (h : rs.all safe=true) : rs.all Row.valid=true := by
  apply List.all_eq_true.mpr
  intro z hz
  have ok := List.all_eq_true.mp h z hz
  cases z with
  | pin a k w =>
    have h : a≤549 ∧ k=5 := of_decide_eq_true ok
    exact decide_eq_true h.1
  | mark a k w =>
    have : k≤7 ∧ 1≤a := of_decide_eq_true ok
    exact decide_eq_true (show k≤17 by omega)

def Five (F : Finset (Finset ℤ)) (B : ℕ) :=
  ∀ C⊆F,(∑ S∈C,min 5 (Defect S))≤B

def unit : Row → ℕ
  | .mark .. => 0
  | .pin _ _ w => w

def rate (rs : List Row) := (rs.map unit).sum

private theorem one {n N l B : ℕ} {F A : Finset (Finset ℤ)}
    (legal : Legal (Ground N) F) (hi : N≤n) (lo : 9≤l) (sub : A⊆F) (caps : Five F B) (top : ∀ S∈A,S.card≤225)
    (z : Row) (ok : safe z=true) :
    100*(∑ S∈A,earned l (MaxAPSize S) (Defect S) z)+factor n l z*(StepAP F 1).card≤fixed n l z+100*(B*unit z) := by
  classical
  cases z with
  | pin a k w =>
    let C := A.filter fun S => MaxAPSize S≤a
    have kind : a≤549 ∧ k=5 := of_decide_eq_true ok
    have cap := caps C ((Finset.filter_subset _ _).trans sub)
    have := kind.2
    subst k
    simp only [earned,fixed,unit,factor,zero_mul,add_zero,zero_add,←Finset.sum_filter,←Finset.mul_sum]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_comm B w]
    exact Nat.mul_le_mul_left w cap
  | mark a k w =>
    have limit : k≤7 ∧ 1≤a := of_decide_eq_true ok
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

theorem scaled {n N l B : ℕ} {F A : Finset (Finset ℤ)}
    (legal : Legal (Ground N) F) (hi : N≤n) (lo : 9≤l) (sub : A⊆F) (caps : Five F B) (top : ∀ S∈A,S.card≤225)
    {rs : List Row} (ok : rs.all safe=true) :
    100*(∑ S∈A,pay rs l (MaxAPSize S) (Defect S))+coeff rs n l*(StepAP F 1).card≤amount rs n l+100*(B*rate rs) := by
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

#print axioms scaled
end JSP233.PrefixCharge
