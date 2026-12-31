module

public import Erdos272.Graded.N339.GradeStretchSide

@[expose] public section
namespace JSP233.GradeOrbit
open StarCompletion
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {n l E t : ℕ} {v x k r : ℤ} {S : Finset ℤ} {A : Finset (Finset ℤ)}

private theorem reach (sub : S⊆Ground n) (tag : Stretch E v S x k r)
    (pos : 0<l) (len : (l:ℤ)≤r) (sg : v=(t:ℤ) ∨ v= -(t:ℤ)) : t≤(n-1)/l := by
  have a := (mem_ground _ _).mp (sub tag.base)
  have b := (mem_ground _ _).mp (sub (tag.run r
    (by have := tag.long;have := tag.gap;have := tag.short;omega) le_rfl))
  have u : (t:ℤ)*r+1≤n := by
    rcases sg with e|e
    · rw [e] at b;omega
    rw [e,neg_mul] at b;omega
  have v := mul_le_mul_of_nonneg_left len (show 0≤(t:ℤ) by omega)
  have h : t*l+1≤n := by exact_mod_cast (show (t:ℤ)*l+1≤n by omega)
  exact (Nat.le_div_iff_mul_le pos).mpr (by omega)

def limit (n l E : ℕ) := (4*E+2)*((n-1)/l)

theorem packedAt {e : ℕ} (pos : 0<l) (law : Legal (Ground n) A)
    (extra : e=E+1 ∨ ∀ S∈A,∀ T∈A,3≤(S∩T).card) (all : ∀ S∈A,endMark l E S) :
    A.card≤2*(E+e)*((n-1)/l) := by
  let D := Finset.Icc 1 ((n-1)/l)
  let H (v : ℤ) := A.filter fun S => ∃ x k r, Stretch E v S x k r
  have sub : A⊆D.biUnion (fun t => H (t:ℤ)∪H (-(t:ℤ))) := by
    intro S hs
    obtain ⟨t,h,x,k,r,len,q|q⟩ := all S hs
    · exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_Icc.mpr ⟨h,
        reach (law.1 S hs) q pos len (.inl rfl)⟩,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,x,k,r,q⟩)⟩
    exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_Icc.mpr ⟨h,
      reach (law.1 S hs) q pos len (.inr rfl)⟩,
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs,x,k,r,q⟩)⟩
  have bound (v : ℤ) (nz : v≠0) : (H v).card≤E+e := by
    have inc : H v⊆A := Finset.filter_subset _ _
    exact ends ⟨fun S h => law.1 S (inc h),
      fun S h T k => law.2 S (inc h) T (inc k)⟩ nz
      (extra.imp_right fun u S h T k => u S (inc h) T (inc k)) (fun _ h => (Finset.mem_filter.mp h).2)
  have eq : 2*(E+e)*((n-1)/l) = ∑ _t∈D,(2*(E+e)) := by
    simp [D,Nat.mul_comm]
  rw [eq]
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))
  intro t ht
  have h := (Finset.mem_Icc.mp ht).1
  refine (Finset.card_union_le ..).trans ?_
  have := bound (t:ℤ) (by omega)
  have := bound (-(t:ℤ)) (by omega)
  omega

theorem packed (pos : 0<l) (law : Legal (Ground n) A) (all : ∀ S∈A,endMark l E S) :
    A.card≤limit n l E := by
  unfold limit
  rw [show 4*E+2=2*(E+(E+1)) by omega]
  exact packedAt pos law (.inl rfl) all

end JSP233.GradeOrbit
