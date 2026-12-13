module

public import Erdos272.Counting.N20258.ConcentratedPopulation20258

@[expose] public section
namespace JSP233.TwinLine
open APCount41 StarCompletion APGeometry SourceBridge208 FarCapacity112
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
inside each residue class after removing the first k+1 sites. Round down before summing. -/
theorem shared_mark {n a k d : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
    (legal : Legal (Ground n) A) (room : k<a) (pos : 0<d)
    (core : ∀ S∈A,MaximumAPCore S (P S)) (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S))
    (large : ∀ S∈A,a+1≤(P S).card) (few : ∀ S∈A,(S\P S).card≤k) (x : ℤ) :
    (A.filter (fun S => x∈S\P S)).card ≤ d*(((n-1)/d-k)/(a-k)) := by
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
  let index (t : ℤ) := (t-1).toNat
  let tag (S : Finset ℤ) := index (Low (P S)) % d
  let slots := Finset.Ico (k+1) ((n-1)/d+1)
  let dots := Finset.range d
  have maps : Set.MapsTo tag (G : Set _) (dots : Set _) :=
    fun S _ => Finset.mem_range.mpr (Nat.mod_lt _ pos)
  have single (r) (_ : r∈dots) :
      (G.filter (fun S => tag S=r)).card ≤ ((n-1)/d-k)/(a-k) := by
    let B := G.filter (fun S => tag S=r)
    have inc : B⊆G := Finset.filter_subset _ _
    have data (t) (ht : t∈B.biUnion part) : index t/d∈slots ∧ index t%d=r := by
      obtain ⟨S,hs,mem⟩ := Finset.mem_biUnion.mp ht
      have valid := sub (inc hs)
      have ground : P S⊆Ground n := (core S valid).1.trans (legal.1 S valid)
      have pt := (Finset.mem_filter.mp mem).1
      have back : t-(d:ℤ)*(↑(k+1:ℕ):ℤ)∈P S :=
        (Finset.mem_filter.mp mem).2 ⟨k+1,by omega⟩
      have h := (mem_ground n t).mp (ground pt)
      have b := (mem_ground n _).mp (ground back)
      have l := (low_spec (show (P S).Nonempty from ⟨t,pt⟩)).1
      have m := (mem_ground n _).mp (ground l)
      constructor
      · apply Finset.mem_Ico.mpr
        constructor
        · apply (Nat.le_div_iff_mul_le pos).mpr
          rw [Nat.mul_comm]
          have p : (↑(d*(k+1):ℕ):ℤ)≤t-1 := by rw [Nat.cast_mul]; omega
          unfold index
          omega
        · exact Nat.lt_succ_of_le (Nat.div_le_div_right (show index t≤n-1 by unfold index; omega))
      · rw [←(Finset.mem_filter.mp hs).2]
        apply Nat.modEq_of_dvd
        unfold index
        obtain ⟨p,hp⟩ := step S valid
        rw [Int.toNat_of_nonneg (by omega : 0≤t-1),Int.toNat_of_nonneg (by omega : 0≤Low (P S)-1)]
        simpa only [sub_sub_sub_cancel_right] using apAt_dvd_sub hp pt l
    have bound : (B.biUnion part).card ≤ slots.card := by
      apply Finset.card_le_card_of_injOn (fun t => index t/d) (fun t ht => (data t ht).1)
      intro i hi j hj eq
      have e := (data i hi).2.trans (data j hj).2.symm
      have q : index i/d=index j/d := eq
      have a := Nat.mod_add_div (index i) d
      rw [e,q,Nat.mod_add_div] at a
      have gp (z) (h : z∈B.biUnion part) : 1≤z := by
        obtain ⟨S,hs,hz⟩ := Finset.mem_biUnion.mp h
        have v := sub (inc hs)
        exact ((mem_ground n z).mp (legal.1 S v ((core S v).1 (Finset.mem_filter.mp hz).1))).1
      have := gp i hi
      have := gp j hj
      unfold index at a
      omega
    apply (Nat.le_div_iff_mul_le (by omega : 0<a-k)).mpr
    calc
      _ = ∑ _S∈B,(a-k) := by simp [B]
      _ ≤ ∑ S∈B,(part S).card := Finset.sum_le_sum (fun S hs => by
        have v := sub (inc hs)
        obtain ⟨p,ap⟩ := step S v
        have ne := isAP_nonempty (core S v).2.1
        exact le_trans (by have := large S v; omega) (interior_size ap ne k))
      _ = (B.biUnion part).card := (Finset.card_biUnion (show (B : Set (Finset ℤ)).PairwiseDisjoint part from fun _ hs _ ht ne => dis (inc hs) (inc ht) ne)).symm
      _ ≤ slots.card := bound
      _ = _ := by unfold slots; rw [Nat.card_Ico]; omega
  have all := Finset.sum_le_sum single
  rw [←Finset.card_eq_sum_card_fiberwise maps,Finset.sum_const,smul_eq_mul,Finset.card_range] at all
  exact all

#print axioms shared_mark
end JSP233.TwinLine
