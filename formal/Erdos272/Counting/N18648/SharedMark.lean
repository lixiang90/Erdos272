module

public import Erdos272.Counting.N20258.ConcentratedPopulation20258

@[expose] public section
namespace JSP233.StrideWindow
open StarCompletion APGeometry SourceBridge208 FarCapacity112
open scoped Classical BigOperators
set_option autoImplicit false

/-- Keep precisely the sites with k+1 predecessors in this progression. -/
private def interior (d : ℤ) (k : ℕ) (P : Finset ℤ) :=
  P.filter (fun t => ∀ i : Fin (k+2), t-d*(i.val : ℤ) ∈ P)

private theorem interior_size {P : Finset ℤ} {d p : ℤ} (ap : APAt d p P)
    (ne : P.Nonempty) (k : ℕ) : P.card-(k+1) ≤ (interior d k P).card := by
  let f := fun j : ℕ => P.min' ne+d*(j : ℤ)
  have term (j : ℕ) (hj : j < P.card) : f j ∈ P := by
    have h : f j ∈ (Finset.range P.card).image f :=
      Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
    rwa [←show P=(Finset.range P.card).image f from apAt_eq_range ap ne] at h
  have maps (j : ℕ) (hj : j ∈ Finset.Ico (k+1) P.card) : f j ∈ interior d k P := by
    obtain ⟨low,high⟩ := Finset.mem_Ico.mp hj
    refine Finset.mem_filter.mpr ⟨term j high,fun i => ?_⟩
    have eq : f j-d*(i.val : ℤ)=f (j-i.val) := by
      dsimp [f]
      rw [Nat.cast_sub (by omega : i.val≤j)]
      ring
    rw [eq]
    exact term _ (by omega)
  have inj : Set.InjOn f (Finset.Ico (k+1) P.card : Set ℕ) := by
    intro i _ j _ eq
    have mul : d*(i : ℤ)=d*(j : ℤ) := add_left_cancel eq
    exact_mod_cast mul_left_cancel₀ ap.1.ne' mul
  simpa only [Nat.card_Ico] using Finset.card_le_card_of_injOn f maps inj

/-- If two retained portions meet, every one of the k+2 sites ending
at the meeting point belongs to both untrimmed progressions. -/
private theorem overlap {P Q : Finset ℤ} {d t : ℤ} {k : ℕ} (pos : 0<d)
    (first : t ∈ interior d k P) (second : t ∈ interior d k Q) : k+2 ≤ (P∩Q).card := by
  let f := fun i : Fin (k+2) => t-d*(i.val : ℤ)
  have maps (i : Fin (k+2)) (_ : i ∈ Finset.univ) : f i ∈ P∩Q :=
    Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp first).2 i,(Finset.mem_filter.mp second).2 i⟩
  have inj : Set.InjOn f (↑(Finset.univ : Finset (Fin (k+2))) : Set _) := by
    intro i _ j _ eq
    have mul : d*(i.val : ℤ)=d*(j.val : ℤ) := sub_right_inj.mp eq
    exact Fin.ext (by exact_mod_cast mul_left_cancel₀ pos.ne' mul)
  simpa using Finset.card_le_card_of_injOn f maps inj

/-- At a fixed exterior point and stride, the trimmed cores pack disjointly
in the original ground. This uses the maximum-core property at just one end. -/
theorem shared_mark {n a k d : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
    (legal : Legal (Ground n) A) (room : k<a)
    (core : ∀ S∈A,MaximumAPCore S (P S)) (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S))
    (large : ∀ S∈A,a+1≤(P S).card) (few : ∀ S∈A,(S\P S).card≤k) (x : ℤ) :
    (A.filter (fun S => x∈S\P S)).card ≤ n/(a-k) := by
  classical
  let G := A.filter (fun S => x∈S\P S)
  let part (S : Finset ℤ) := interior d k (P S)
  have sub : G ⊆ A := Finset.filter_subset _ _
  have dis : (G : Set (Finset ℤ)).PairwiseDisjoint part := by
    intro S hs T ht ne
    obtain ⟨p,hp⟩ := step S (sub hs)
    obtain ⟨q,hq⟩ := step T (sub ht)
    apply Finset.disjoint_left.mpr
    intro t ts tt
    have small := MarkedCoreEnds20258.marked_overlap legal (sub hs) (sub ht) ne
      (maximum_core_is_maximal (core S (sub hs))) (core T (sub ht)).1
      (apAt_rebase hp (Finset.mem_filter.mp ts).1) (apAt_rebase hq (Finset.mem_filter.mp tt).1)
      (Finset.mem_filter.mp hs).2 (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).2).1
      (few S (sub hs)) (by decide : 2≤2) (fun _ => StepClass208.ratio_two)
      (fun R ap inc => (core S (sub hs)).2.2 R inc ap)
    have big := overlap hp.1 ts tt
    simp only [Nat.reduceSub,Nat.div_one] at small
    omega
  have inside : G.biUnion part ⊆ Ground n := by
    intro t ht
    obtain ⟨S,hs,mem⟩ := Finset.mem_biUnion.mp ht
    exact legal.1 S (sub hs) ((core S (sub hs)).1 (Finset.mem_filter.mp mem).1)
  apply (Nat.le_div_iff_mul_le (by omega : 0<a-k)).mpr
  calc
    _ = ∑ _S∈G,(a-k) := by simp [G]
    _ ≤ ∑ S∈G,(part S).card := Finset.sum_le_sum (fun S hs => by
      obtain ⟨p,ap⟩ := step S (sub hs)
      have ne := isAP_nonempty (core S (sub hs)).2.1
      exact le_trans (by have := large S (sub hs); omega)
        (interior_size ap ne k))
    _ = (G.biUnion part).card := (Finset.card_biUnion dis).symm
    _ ≤ n := (Finset.card_le_card inside).trans_eq (ground_card n)

end JSP233.StrideWindow
