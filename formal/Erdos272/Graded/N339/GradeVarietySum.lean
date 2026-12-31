module

public import Erdos272.Graded.N339.GradeVarietyStar
import all Erdos272.Graded.N365.GradeSideCount

@[expose] public section
namespace JSP233.GradeVariety
open StarCompletion APGeometry APCount41 SourceBridge208 GradeOrbit
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d p x y z a b c v : ℤ} {S T P : Finset ℤ} {E n t : ℕ}
    {A : Finset (Finset ℤ)}

def partialCost (n E : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => partialCost n E i+cost n E (i+1)

def budget (n E : ℕ) := partialCost n E ((n-1)/(E+1))

theorem population (law : Legal (Ground n) A) (lo : 3≤E)
    (all : ∀ S∈A,mixed E S) : A.card≤budget n E := by
  let D := Finset.Icc 1 ((n-1)/(E+1))
  let H (t : ℕ) := A.filter fun S => ∃ x,Tag E t S x
  have sub : A⊆D.biUnion H := by
    intro S s
    obtain ⟨t,pos,x,g⟩ := all S s
    refine Finset.mem_biUnion.mpr ⟨t,Finset.mem_Icc.mpr ⟨pos,?_⟩,Finset.mem_filter.mpr ⟨s,x,g⟩⟩
    have inc := (show line S t x⊆S from Finset.filter_subset ..).trans (law.1 S s)
    have lim : (t:ℤ)*((E:ℤ)+1)≤(n:ℤ)-1 := by
      rcases g.2 with h|h
      · obtain ⟨a,b,_⟩ := GradeOrbit.span inc h pos (.inl rfl)
        have := b rfl
        omega
      obtain ⟨a,_,b⟩ := GradeOrbit.span inc h pos (.inr rfl)
      have := b rfl
      omega
    have small : t*(E+1)+1≤n := by exact_mod_cast (show (t:ℤ)*(E+1)+1≤n by omega)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have eq (u : ℕ) : partialCost n E u=∑ t∈Finset.Icc 1 u,cost n E t := by
    induction u with
    | zero => simp [partialCost]
    | succ t ih => rw [partialCost,Finset.sum_Icc_succ_top (by omega),ih]
  rw [budget,eq]
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))
  intro t ht
  have pos := (Finset.mem_Icc.mp ht).1
  have inc : H t⊆A := Finset.filter_subset _ _
  exact step ⟨fun S h => law.1 S (inc h),fun S h T k => law.2 S (inc h) T (inc k)⟩
    pos lo (fun _ h => (Finset.mem_filter.mp h).2)

end
end JSP233.GradeVariety
