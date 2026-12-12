module

public import Erdos272.Retention.N6500.RowRatio

@[expose] public section
namespace JSP233.RowHall
open StarCompletion StaircaseGeometry AffineLine30 CrossLine30 StepHall33 ThinCore36 RowSupply
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def pool (A B : ℕ) (p : ℕ×ℕ) : Finset (Finset ℤ) :=
  if p.2≤B then PrimitiveBadPairs (Window p.1 p.2) else PositiveRowPool A (key p.2)

/-- Rows with the same key come from the key itself or its successor.
Only a key congruent to five modulo six can have the second source. -/
private theorem fibre (U : Finset (ℕ×ℕ)) (H r : ℕ) (bound : ∀ p∈U, p.1≤H) :
    (U.filter (fun p => key p.2=r)).card ≤ H+1+(if 6∣r+1 then H+1 else 0) := by
  have left := row_fibre_card U H r bound
  have right := row_fibre_card U H (r+1) bound
  split
  · apply le_trans _ (Nat.add_le_add left right)
    apply le_trans _ (Finset.card_union_le ..)
    apply Finset.card_le_card
    intro p hp
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hp
    unfold key at h
    have : p.2=r ∨ p.2=r+1 := by split at h <;> omega
    exact Finset.mem_union.mpr (this.imp (fun e => Finset.mem_filter.mpr ⟨m,e⟩)
      (fun e => Finset.mem_filter.mpr ⟨m,e⟩))
  · apply le_trans _ (Nat.le_add_right (H+1) 0)
    apply le_trans _ left
    apply Finset.card_le_card
    intro p hp
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hp
    unfold key at h
    exact Finset.mem_filter.mpr ⟨m,by split at h <;> omega⟩

theorem row_disjoint (C : Finset (ℕ×ℕ)) (A B : ℕ) (skip : ¬6∣B+1) :
    Disjoint
      ((C.filter (fun p => p.2≤B)).biUnion (fun p => PrimitiveBadPairs (Window p.1 p.2)))
      ((C.filter (fun p => ¬p.2≤B)).biUnion (fun p => PositiveRowPool A (key p.2))) := by
  apply Finset.disjoint_left.mpr
  intro Q hshort hlong
  obtain ⟨p,hp,hQp⟩ := Finset.mem_biUnion.mp hshort
  obtain ⟨q,hq,hQq⟩ := Finset.mem_biUnion.mp hlong
  have hpB := (Finset.mem_filter.mp hp).2
  have hqB := (Finset.mem_filter.mp hq).2
  have hsub := (mem_primitiveBadPairs _ _).mp hQp
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hQq
  have high : B<key q.2 := by unfold key; split <;> omega
  have hqmem : (key q.2:ℤ)∈Q := by rw [←he]; simp
  have hh := hsub.1 hqmem
  rw [Window,Finset.mem_Icc] at hh
  omega

theorem joint_hall_from_short_bound (C : Finset (ℕ×ℕ)) (A B H ε : ℕ)
    (hshort : ∀ S⊆C, (∀ p∈S, p.2≤B) →
      S.card≤(S.biUnion (fun p => PrimitiveBadPairs (Window p.1 p.2))).card+ε)
    (hleft : ∀ p∈C, p.1≤H)
    (skip : ¬6∣B+1) (hphi : ∀ p∈C, B<p.2 → fee A H (key p.2)≤Nat.totient (key p.2)) :
    ∀ T⊆C, T.card≤(T.biUnion (pool A B)).card+ε := by
  intro T hTC
  let S := T.filter (fun p => p.2≤B)
  let U := T.filter (fun p => ¬p.2≤B)
  have hST : S⊆T := Finset.filter_subset _ _
  have hUT : U⊆T := Finset.filter_subset _ _
  have hs := hshort S (hST.trans hTC) (fun p hp => (Finset.mem_filter.mp hp).2)
  have hu := graded_hall_count U (fun p => key p.2) (PositiveRowPool A)
    (fun r _ s _ hne => positive_row_pools_disjoint A r s hne) (by
      intro r hr
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
      have hf := fibre U H (key p.2) (fun q hq => hleft q (hTC (hUT hq)))
      have hr0 := row_residue_card A (key p.2)
      have hp0 : p∈C := hTC (hUT hp)
      have hpB : B<p.2 := by have hh := (Finset.mem_filter.mp hp).2; omega
      have htot := hphi p hp0 hpB
      unfold fee at htot
      rw [positive_row_pool_card]
      omega) U (Finset.Subset.refl U)
  have hcount : S.card+U.card=T.card :=
    Finset.card_filter_add_card_filter_not (s:=T) (fun p => p.2≤B)
  have hdis := row_disjoint T A B skip
  have hpool : T.biUnion (pool A B)=
      (S.biUnion (fun p => PrimitiveBadPairs (Window p.1 p.2)))∪
        (U.biUnion (fun p => PositiveRowPool A (key p.2))) := by
    ext Q
    constructor
    · intro hQ
      obtain ⟨p,hp,hpQ⟩ := Finset.mem_biUnion.mp hQ
      by_cases hpB : p.2≤B
      · apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hpB⟩,
          by simpa only [pool,ite_eq_left hpB] using hpQ⟩
      · apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hpB⟩,
          by simpa only [pool,ite_eq_right hpB] using hpQ⟩
    · intro hQ
      rcases Finset.mem_union.mp hQ with hQ | hQ
      · obtain ⟨p,hp,hpQ⟩ := Finset.mem_biUnion.mp hQ
        obtain ⟨hpT,hpB⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_biUnion.mpr ⟨p,hpT,by simpa only [pool,ite_eq_left hpB] using hpQ⟩
      · obtain ⟨p,hp,hpQ⟩ := Finset.mem_biUnion.mp hQ
        obtain ⟨hpT,hpB⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_biUnion.mpr ⟨p,hpT,by simpa only [pool,ite_eq_right hpB] using hpQ⟩
  have hcard := Finset.card_union_of_disjoint hdis
  change ((S.biUnion (fun p => PrimitiveBadPairs (Window p.1 p.2)))∪
      U.biUnion (fun p => PositiveRowPool A (key p.2))).card=
      (S.biUnion (fun p => PrimitiveBadPairs (Window p.1 p.2))).card+
        (U.biUnion (fun p => PositiveRowPool A (key p.2))).card at hcard
  rw [hpool,hcard]
  omega

theorem joint_hall (C : Finset (ℕ×ℕ)) (A B H : ℕ)
    (hvalid : ∀ p∈C, 3≤p.1+p.2) (hleft : ∀ p∈C, p.1≤H)
    (skip : ¬6∣B+1) (hphi : ∀ p∈C, B<p.2 → fee A H (key p.2)≤Nat.totient (key p.2)) :
    ∀ T⊆C, T.card≤(T.biUnion (pool A B)).card+1 :=
  joint_hall_from_short_bound C A B H 1
    (fun S hSC _ => coordinate_subfamily_hall S (fun p hp => hvalid p (hSC hp))) hleft skip hphi

theorem joint_thin_hall (C : Finset (ℕ×ℕ)) (A B H : ℕ)
    (hvalid : ∀ p∈C, 3≤p.1+p.2) (hleft : ∀ p∈C, p.1≤H) (hH : H≤1)
    (skip : ¬6∣B+1) (hphi : ∀ p∈C, B<p.2 → fee A H (key p.2)≤Nat.totient (key p.2)) :
    ∀ T⊆C, T.card≤(T.biUnion (pool A B)).card := by
  have hh := joint_hall_from_short_bound C A B H 0 (by
    intro S hSC _
    have hs := coordinate_subfamily_thin_hall S (fun p hp => hvalid p (hSC hp))
      (fun p hp => (hleft p (hSC hp)).trans hH)
    simpa only [add_zero] using hs) hleft skip hphi
  simpa only [add_zero] using hh

theorem joint_geometry (A B : ℕ) (skip : ¬6∣B+1) (p : ℕ×ℕ) (Q : Finset ℤ)
    (hA : 1≤A) (hB : 2≤B) (hQ : Q∈pool A B p) :
    Q⊆Window p.1 p.2 ∧ IsPrimitiveBadPair Q ∧
      ((∀ x∈Q, x≤(B:ℤ)) ∨ (∀ x∈Q, (A:ℤ)≤x)) := by
  by_cases hpB : p.2≤B
  · rw [pool,ite_eq_left hpB] at hQ
    obtain ⟨hsub,hprim⟩ := (mem_primitiveBadPairs _ _).mp hQ
    refine ⟨hsub,hprim,Or.inl ?_⟩
    intro x hx
    have hh := hsub hx
    rw [Window,Finset.mem_Icc] at hh
    omega
  · rw [pool,ite_eq_right hpB] at hQ
    have high : B<key p.2 := by unfold key; split <;> omega
    have sub : key p.2≤p.2 := by unfold key; split <;> omega
    obtain ⟨hsub,hprim,_,hlow,_⟩ := positive_row_pool_geometry A p.1 (key p.2) hA (by omega) Q hQ
    refine ⟨?_,hprim,Or.inr hlow⟩
    intro x hx
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp (hsub hx)
    exact Finset.mem_Icc.mpr ⟨l,r.trans (by exact_mod_cast sub)⟩

theorem joint_matching (C : Finset (ℕ×ℕ)) (A B H : ℕ)
    (hA : 1≤A) (hB : 2≤B)
    (hvalid : ∀ p∈C, 3≤p.1+p.2) (hleft : ∀ p∈C, p.1≤H)
    (skip : ¬6∣B+1) (hphi : ∀ p∈C, B<p.2 → fee A H (key p.2)≤Nat.totient (key p.2)) :
    ∃ f : C→Option (Finset ℤ), Function.Injective f ∧
      ∀ p, f p=none ∨ ∃ Q, f p=some Q ∧ Q⊆Window p.val.1 p.val.2 ∧
        IsPrimitiveBadPair Q ∧
          ((∀ x∈Q, x≤(B:ℤ)) ∨ (∀ x∈Q, (A:ℤ)≤x)) := by
  obtain ⟨f,hf,hm⟩ := hall_with_dummy C (pool A B)
    (joint_hall C A B H hvalid hleft skip hphi)
  refine ⟨f,hf,?_⟩
  intro p
  rcases Finset.mem_insert.mp (hm p) with he | he
  · exact Or.inl he
  · obtain ⟨Q,hQ,he⟩ := Finset.mem_image.mp he
    have hg := joint_geometry A B skip p.val Q hA hB hQ
    exact Or.inr ⟨Q,he.symm,hg.1,hg.2.1,hg.2.2⟩

theorem joint_matching_with_dummy_geometry (C : Finset (ℕ×ℕ)) (A B H : ℕ)
    (hA : 1≤A) (hB : 2≤B)
    (hvalid : ∀ p∈C, 3≤p.1+p.2) (hleft : ∀ p∈C, p.1≤H)
    (skip : ¬6∣B+1) (hphi : ∀ p∈C, B<p.2 → fee A H (key p.2)≤Nat.totient (key p.2)) :
    ∃ f : C→Option (Finset ℤ), Function.Injective f ∧
      (∀ p, f p=none → 2≤H) ∧
      ∀ p, f p=none ∨ ∃ Q, f p=some Q ∧ Q⊆Window p.val.1 p.val.2 ∧
        IsPrimitiveBadPair Q ∧
          ((∀ x∈Q, x≤(B:ℤ)) ∨ (∀ x∈Q, (A:ℤ)≤x)) := by
  by_cases hH : H≤1
  · obtain ⟨f,hf,hm⟩ := hall_without_dummy C (pool A B)
      (joint_thin_hall C A B H hvalid hleft hH skip hphi)
    refine ⟨fun p => some (f p),(Option.some_injective _).comp hf,?_,?_⟩
    · intro p hn
      simp at hn
    · intro p
      have hg := joint_geometry A B skip p.val (f p) hA hB (hm p)
      exact Or.inr ⟨f p,rfl,hg.1,hg.2.1,hg.2.2⟩
  · obtain ⟨f,hf,hm⟩ := joint_matching C A B H hA hB hvalid hleft skip hphi
    exact ⟨f,hf,fun _ _ => by omega,hm⟩

#print axioms joint_matching_with_dummy_geometry
end
end JSP233.RowHall
