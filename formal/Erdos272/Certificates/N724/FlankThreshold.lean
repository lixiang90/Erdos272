module

public import Erdos272.Certificates.N724.FlankCut

@[expose] public section
namespace JSP233.FlankPanel
open StarCompletion PrivatePairExistence FirstSparseCut20258 Density41
open Dual1310Window (Cross)
open CrowdedWindow (middle shape)
open scoped Classical
set_option autoImplicit false
variable (M : Estimate)

/-- More than N members under the cutoff force both a nontrivial
intersection and a witness missing each point other than the root. -/
private theorem crowded {N m v : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (law : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤M.ceiling) (base : 5≤v) (vm : v<m)
    (many : N<((CrookedMembers F).filter (fun S => S.card≤v)).card) :
    Cross N F c v ∧ Caps M N F (v-1) (middle m v) := by
  classical
  let D := (CrookedMembers F).filter (fun S => S.card≤v)
  have sub : D⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have bad : ∀ S∈D, ¬IsAP S := fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have size : ∀ S∈D,S.card≤v := fun _ hs => (Finset.mem_filter.mp hs).2
  have through (S) (hs : S∈D) : c∈S := by
    have := size S hs
    have bound := cut.sparse
    by_contra miss
    have := cut.minimum S (actual_sparse_membership.mpr ⟨sub hs,bad S hs,by omega⟩) miss
    omega
  have manyD : N<D.card := many
  have cross : Cross N F c v := by
    intro x _ ne
    by_contra! none
    have cap := AnchorCompletion38.actual_two_point_crooked_ground_capacity (Ground N) D c x ne.symm
      (Finset.card_pos.mp (by omega)) ⟨fun S hs => law.1 S (sub hs),
        fun S hs U hu => law.2 S (sub hs) U (sub hu)⟩ bad through (by
          intro S hs
          by_contra out
          exact not_lt_of_ge (size S hs) (none S (sub hs) (through S hs) out))
    rw [ground_card] at cap
    omega
  refine ⟨cross,?_⟩
  have pair : ∃ S∈D,∃ U∈D,S≠U ∧ 2≤(S∩U).card := by
    by_contra! none
    have other (S) (hs : S∈D) : ∃ x∈S,x≠c := by
      by_contra! no
      have eq : S={c} := by
        ext x
        rw [Finset.mem_singleton]
        exact ⟨no x,by rintro rfl; exact through S hs⟩
      exact bad S hs (eq ▸ singleton_isAP c)
    choose! f mem diff using other
    have cap := Finset.card_le_card_of_injOn f
      (show Set.MapsTo f (↑D : Set (Finset ℤ)) (↑(Ground N) : Set ℤ) from
        fun S hs => law.1 S (sub hs) (mem S hs)) (by
          intro S hs U hu eq
          by_contra ne
          exact not_le_of_gt (none S hs U hu ne) (Finset.one_lt_card.mpr
            ⟨_,Finset.mem_inter.mpr ⟨mem S hs,eq.symm ▸ mem U hu⟩,c,
              Finset.mem_inter.mpr ⟨through S hs,through U hu⟩,diff S hs⟩))
    rw [ground_card] at cap
    omega
  obtain ⟨S,hs,U,hu,ne,two⟩ := pair
  have less : (S∩U).card<v := by
    by_contra! ge
    have eq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : S∩U⊆S) ((size S hs).trans ge)
    exact bad S hs (eq ▸ law.2 S (sub hs) U (sub hu) ne)
  exact rooted M law cut hi base vm cross (sub hs) (sub hu) (size S hs) (size U hu)
    (through S hs) (through U hu) two less

/-- Use the first height with more than N crooked members. If this
does not happen below m and every intersection at m is a singleton
or a coatom, an extra layer can be paid for separately. -/
theorem threshold {N m K : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (law : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤M.ceiling) (k : 5≤K) (km : K<m) :
    (∃ v,K≤v ∧ v≤m ∧ (v<m → Cross N F c v) ∧
      (K<v → ((CrookedMembers F).filter (fun S => S.card<v)).card≤N) ∧
      Caps M N F (v-1) (middle m v)) ∨
    (((CrookedMembers F).filter (fun S => S.card<m)).card≤N ∧
      ((CrookedMembers F).filter (fun S => S.card=m)).card≤m*N) := by
  classical
  let H := CrookedMembers F
  let P (v : ℕ) := K≤v ∧ (m≤v ∨ N<(H.filter (fun S => S.card≤v)).card)
  have ex : ∃ v, P v := ⟨m,km.le,.inl le_rfl⟩
  let v := Nat.find ex
  have vm : v≤m := Nat.find_min' ex ⟨km.le,.inl le_rfl⟩
  have spec : P v := Nat.find_spec ex
  have kv := spec.1
  have few (lt : K<v) : (H.filter (fun S => S.card<v)).card≤N := by
    by_contra! more
    apply Nat.find_min ex (show v-1<v by omega)
    exact ⟨by omega,.inr (more.trans_le (Finset.card_le_card (show H.filter (fun S => S.card<v) ⊆ H.filter (fun S => S.card≤v-1) by
      intro S hs; obtain ⟨mem,h⟩ := Finset.mem_filter.mp hs; exact Finset.mem_filter.mpr ⟨mem,by omega⟩)))⟩
  rcases vm.eq_or_lt with eq|lt
  swap
  · obtain ⟨cr,cap⟩ := crowded M law cut hi (k.trans kv) lt (spec.2.resolve_left (not_le.mpr lt))
    exact .inl ⟨v,kv,vm,fun _ => cr,few,cap⟩
  rw [eq] at few
  let A := H.filter fun S => S.card=m
  have sub : A ⊆ CrookedMembers F := Finset.filter_subset _ _
  have mem {S : Finset ℤ} (hS : S ∈ A) := (Finset.mem_filter.mp (sub hS)).1
  have size (S : Finset ℤ) (hs : S ∈ A) : S.card=m := (Finset.mem_filter.mp hs).2
  by_cases mid : ∃ S ∈ A, ∃ T ∈ A, 2 ≤ (S ∩ T).card ∧ (S ∩ T).card ≤ m-2
  · obtain ⟨S,hs,U,hu,low,high⟩ := mid
    exact .inl ⟨m,km.le,le_rfl,fun h => False.elim ((lt_irrefl m) h),few,
      unrooted M law cut hi (by omega) (mem hs) (mem hu) (size S hs).le (size U hu).le low high⟩
  refine .inr ⟨few km,?_⟩
  have hm := k.trans km.le
  by_cases ne : A.Nonempty
  · obtain ⟨P,hP⟩ := ne
    have geometry : Legal (Ground N) A :=
      ⟨fun S hs => law.1 S (mem hs), fun S hs T ht => law.2 S (mem hs) T (mem ht)⟩
    have shapes (S : Finset ℤ) (hs : S ∈ A) (T : Finset ℤ) (ht : T ∈ A) (st : S ≠ T)
        (two : 2 ≤ (S ∩ T).card) : (S ∩ T).card=m-1 := by
      have lt : (S ∩ T).card < m := by
        by_contra! ge
        have eqS := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : S ∩ T ⊆ S) ((size S hs).le.trans ge)
        have eqT := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : S ∩ T ⊆ T) ((size T ht).le.trans ge)
        exact st (eqS.symm.trans eqT)
      have notLow : ¬ (S ∩ T).card ≤ m-2 := fun h => mid ⟨S,hs,T,ht,two,h⟩
      omega
    have hit (S : Finset ℤ) (hs : S ∈ A) : (P ∩ S).Nonempty := by
      by_cases eqn : P=S
      · simpa [eqn] using (Finset.card_pos.mp (by rw [size S hs]; omega) : S.Nonempty)
      · exact isAP_nonempty (law.2 P (mem hP) S (mem hs) eqn)
    simpa only [size P hP] using CoatomLayer20258.layer_count hm geometry (fun _ hs => (Finset.mem_filter.mp (sub hs)).2) size shapes hit
  · change A.card ≤ m*N
    simp [Finset.not_nonempty_iff_eq_empty.mp ne]

#print axioms threshold
end JSP233.FlankPanel
