module

public import Erdos272.Counting.N88404.APClassFrame88404

@[expose] public section
namespace JSP233.CenterFill
open StarCompletion APShadowCapacity16858 IntervalShadowFrame291012
open IntervalFamilyEndpoints16858 IntervalMixedShadow16858 UnitShadowGeometry291012
open APClassFrame88404 AffineLine30 AffineShadow94488
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def slots (k : ℕ) := (k+1).choose 2 - 1

/-- There are j intervals of length j through c. Grouping by length
constructs the whole triangle without inspecting any ground points. -/
theorem triangle (c : ℤ) {k : ℕ} (lo : 1≤k) :
    ∃ D : Finset (Finset ℤ), D.card+1=(k+1).choose 2 ∧
    ∀ S∈D, c∈S ∧ 2≤S.card ∧ S.card≤k ∧ S⊆Finset.Icc (c-k) (c+k) ∧
      ∃ a b : ℤ, S=Finset.Icc a b := by
  induction k, lo using Nat.le_induction with
  | base => exact ⟨∅,by decide,by simp⟩
  | succ k pos ih =>
    obtain ⟨D,size,old⟩ := ih
    let f := fun i : ℕ => Finset.Icc (c-i) (c+k-i)
    let T := (Finset.range (k+1)).image f
    have low (i : ℕ) : c-i ∈ f i := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
    have inj : Set.InjOn f ↑(Finset.range (k+1)) := by
      intro i _ j _ eq
      have a := low i
      have b := low j
      rw [eq] at a
      rw [←eq] at b
      have := (Finset.mem_Icc.mp a).1
      have := (Finset.mem_Icc.mp b).1
      omega
    have num : T.card=k+1 := (Finset.card_image_of_injOn inj).trans (Finset.card_range _)
    have len (i : ℕ) : (f i).card=k+1 := by unfold f; rw [Int.card_Icc]; omega
    have dis : Disjoint D T := Finset.disjoint_left.mpr (by
      intro S hs ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      have := (old _ hs).2.2.1
      have := len i
      omega)
    refine ⟨D∪T,?_,?_⟩
    · rw [Finset.card_union_of_disjoint dis,num,Nat.choose_succ_succ (k+1) 1,Nat.choose_one_right,show Nat.succ 1=2 from rfl]
      omega
    intro S hs
    rcases Finset.mem_union.mp hs with h|h
    · obtain ⟨cc,a,b,u,v⟩ := old S h
      refine ⟨cc,a,by omega,?_,v⟩
      intro y hy
      have := Finset.mem_Icc.mp (u hy)
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have bound := Finset.mem_range.mp hi
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by rw [len];omega,(len i).le,?_,_,_,rfl⟩
    intro y hy
    have := Finset.mem_Icc.mp hy
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

/-- In the absence of a central interval, every endpoint pair lies
in one of two strips. The sum of the two side lengths is at most w. -/
theorem strips {n k : ℕ} {c : ℤ} {U : Finset (Finset ℤ)}
    (hc : c∈Ground n) (inside : ∀ S∈U,S⊆Ground n) (all : ∀ S∈U,c∈S)
    (ints : ∀ S∈U,∃ a b : ℤ,S=Finset.Icc a b) (two : ∀ S∈U,2≤S.card)
    (pos : 1≤k) (thin : ¬∃ S∈U,Finset.Icc (c-k) (c+k)⊆S) :
    U.card≤k*(n-1) := by
  obtain ⟨A,B,span,env,grid,_,_⟩ := actual_frame_enclosed hc inside all ints two
  have limit : Pairs c A B U ⊆ (Finset.range (k-1) ×ˢ Finset.range B) ∪
      (Finset.range A ×ˢ Finset.range (k-1)) := by
    intro p hp
    obtain ⟨a,b⟩ := Finset.mem_product.mp (grid hp)
    simp only [Finset.mem_union,Finset.mem_product,a,b,and_true,true_and]
    simp only [Finset.mem_range]
    by_contra! large
    obtain ⟨S,hs,sub⟩ := pairs_cover ints p hp
    refine thin ⟨S,hs,fun x hx => sub ?_⟩
    have := Finset.mem_Icc.mp hx
    unfold Left Right
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have cap := (Finset.card_le_card limit).trans (Finset.card_union_le ..)
  rw [Finset.card_product,Finset.card_product,Finset.card_range,Finset.card_range,Finset.card_range] at cap
  have eq : k*(A+B)=A+B+((k-1)*B+A*(k-1)) := by
    conv => lhs; arg 1; rw [←Nat.sub_add_cancel pos]
    ring
  exact (actual_count_bound env all ints two).trans
    (le_trans (by rw [eq]; omega : A+B+(Pairs c A B U).card≤k*(A+B)) (Nat.mul_le_mul_left _ span))

end
end JSP233.CenterFill
