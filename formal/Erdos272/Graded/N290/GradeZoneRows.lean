module

public import Erdos272.Graded.N290.GradeZoneLedger
import all Erdos272.Graded.N400.GradeSaving
import all Erdos272.Graded.N400.GradeCharge

@[expose] public section
namespace JSP233.GradeZone
open StarCompletion FirstSparseCut20258 GradeWindow PrivatePairExistence SourceBridge208
open APClasses88404 Density41 IntrinsicTriples208 SparseSmall39
open PrefixCharge (safe rate Five unit)
open RowWindow (Row)
open PrimitiveWindow (pay earned)
open GradeMass (mass)
open GradeOmit (factor coeff Dense ready revised sumPrices share)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {N m u j : ℕ} {rs : List Row} {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

def multi (edge n l : ℕ) (z : Row) :=
  match z with
  | .mark _ k _ => if k=1 then 0 else factor edge n l z
  | .pin _ _ _ => 0

def extra (edge : ℕ) (rs : List Row) (n l : ℕ) :=
  (rs.map (multi edge n l)).sum

/-- Only the terms priced via zones use the enlarged interval count. -/
theorem scaled (edge : ℕ) (start : 290≤N)
    (dense : edge≠0 → Dense N edge (StepAP F 1).card ∧ ready N edge m)
    (law : Legal (Ground N) F) (ext : Extension F N j) (cut : Cut N F u c T) (lo : 7≤m)
    (sub : A⊆F) (base : ∀ S∈A,2≤S.card) (top : ∀ S∈A,S.card≤225) (ok : rs.all safe=true) :
    100*(∑ S∈A,pay rs m (MaxAPSize S) (Defect S))+
      coeff edge rs N m*(StepAP F 1).card+extra edge rs N m*j≤sumPrices edge rs N u m+100*(mass F*rate rs) := by
  have caps : Five F (mass F) := fun _ h => Finset.sum_le_sum_of_subset h
  have row (z : Row) (hz : safe z=true) :
      100*(∑ S∈A,earned m (MaxAPSize S) (Defect S) z)+
        factor edge N m z*(StepAP F 1).card+multi edge N m z*j≤revised edge N u m z+100*(mass F*unit z) := by
    cases z with
    | pin a k w =>
      rw [multi,Nat.zero_mul,Nat.add_zero]
      exact GradeCharge.one law le_rfl (by decide : 9≤9) sub caps top (.pin a k w) hz
    | mark a k w =>
      by_cases cond : k=1
      swap
      · rw [multi,ite_eq_right cond,Nat.add_assoc,←Nat.mul_add,revised,ite_eq_right cond,factor,ite_eq_right cond]
        have limit : k≤7 ∧ 1≤a := of_decide_eq_true hz
        let C := A.filter fun S => MaxAPSize S≤a ∧ Defect S≤k ∧ m≤MaxAPSize S+k
        have bound := improved (a:=max 1 (m-1-k)) (b:=a) (k:=k) law ext
          ((show C⊆A from Finset.filter_subset _ _).trans sub) (by omega)
          (fun S hs => by
            obtain ⟨mem,_,_,hit⟩ := Finset.mem_filter.mp hs
            have := two_le_maxAPSize (base S mem)
            omega)
          (fun S hs => (Finset.mem_filter.mp hs).2.1)
          (fun S hs => (Finset.mem_filter.mp hs).2.2.1) (share edge N m a k) w
        simp only [earned,unit,Nat.mul_zero,Nat.add_zero,←Finset.sum_filter,←Finset.mul_sum]
        exact bound
      rw [multi,ite_eq_left cond,Nat.zero_mul,Nat.add_zero]
      simpa only [pay,sumPrices,coeff,rate,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero]
        using GradeOmit.scaled (rs:=[.mark a k w]) edge start dense law cut lo sub base top (by simpa using hz)
  induction rs with
  | nil => simp [pay,sumPrices,coeff,extra,rate]
  | cons z rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have more := ih ok.2
    have first := row z ok.1
    simp only [pay,sumPrices,coeff,extra,rate,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at more ⊢
    rw [Nat.add_mul,Nat.add_mul _ _ j,Nat.mul_add (mass F),Nat.mul_add 100]
    omega

end JSP233.GradeZone
