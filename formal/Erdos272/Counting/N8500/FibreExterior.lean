module

public import Erdos272.Counting.APTail208
public import Erdos272.Resources.ActualExterior208

@[expose] public section
namespace JSP233.FibreExterior
open StarCompletion APGeometry APCount41 HarmonicAbel29
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Adjoin the unused left endpoint c to the endpoint image before
counting residues. The resulting extra point cancels the rounding term. -/
theorem rectangle {N c R d : ℕ} {F : Finset (Finset ℤ)}
    (root : (c:ℤ)∈Ground N) (law : Legal (Ground N) F)
    (through : ∀ S∈F,(c:ℤ)∈S) (step : ∀ S∈F,∃ p,APAt (d:ℤ) p S)
    (ends : ∀ S∈F,Low S≠(c:ℤ) ∧ (R:ℤ)≤High S) :
    F.card≤(c/d)*((N-R)/d+1) := by
  let lo := fun S => (Low S).toNat
  let hi := fun S => (High S).toNat
  let A := F.image lo
  let B := F.image hi
  have ne (S) (hs : S∈F) : S.Nonempty := ⟨_,through S hs⟩
  have left (S) (hs : S∈F) : 1≤lo S ∧ lo S<c ∧ (lo S:ℤ)=Low S := by
    have a := (mem_ground N _).mp (law.1 S hs (low_spec (ne S hs)).1)
    have b := (low_spec (ne S hs)).2 _ (through S hs)
    have e := (ends S hs).1
    dsimp [lo]; omega
  have right (S) (hs : S∈F) : R≤hi S ∧ hi S≤N ∧ (hi S:ℤ)=High S := by
    have a := (mem_ground N _).mp (law.1 S hs (high_spec (ne S hs)).1)
    have e := (ends S hs).2
    dsimp [hi]; omega
  have ca : A.card≤c/d := by
    have count : (insert c A).card≤(c-1)/d+1 := by
      apply APExterior50.actual_residue_interval_card (a:=c) (u:=1) (v:=c)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|m
        · have := (mem_ground N _).mp root
          exact Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
        obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp m
        exact Finset.mem_Icc.mpr ⟨(left S hs).1,(left S hs).2.1.le⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|m
        · exact Nat.ModEq.refl _
        obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp m
        obtain ⟨_,p⟩ := step S hs
        apply Nat.modEq_of_dvd
        rw [(left S hs).2.2]
        exact apAt_dvd_sub p (through S hs) (low_spec (ne S hs)).1
    have absent : c∉A := by
      intro m
      obtain ⟨S,hs,eq⟩ := Finset.mem_image.mp m
      exact (left S hs).2.1.ne eq
    rw [Finset.card_insert_of_notMem absent] at count
    exact (Nat.le_of_succ_le_succ count).trans (Nat.div_le_div_right (Nat.sub_le c 1))
  have cb : B.card≤(N-R)/d+1 := by
    apply APExterior50.actual_residue_interval_card (a:=c)
    · intro x hx
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr ⟨(right S hs).1,(right S hs).2.1⟩
    · intro x hx
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_,p⟩ := step S hs
      apply Nat.modEq_of_dvd
      rw [(right S hs).2.2]
      exact apAt_dvd_sub p (through S hs) (high_spec (ne S hs)).1
  let f (S) := (lo S,hi S)
  have into : Set.MapsTo f F (A.product B) := fun S hs =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem lo hs,Finset.mem_image_of_mem hi hs⟩
  have inj : Set.InjOn f (↑F : Set (Finset ℤ)) := by
    intro S hs T ht eq
    have l : lo S=lo T := congrArg Prod.fst eq
    have h : hi S=hi T := congrArg Prod.snd eq
    obtain ⟨_,p⟩ := step S hs
    obtain ⟨_,q⟩ := step T ht
    exact same_step_equal_of_endpoints (ne S hs) (ne T ht) p q
      (by rw [←(left S hs).2.2,←(left T ht).2.2,l])
      (by rw [←(right S hs).2.2,←(right T ht).2.2,h])
  exact (Finset.card_le_card_of_injOn f into inj).trans
    ((Finset.card_product A B).le.trans (Nat.mul_le_mul ca cb))

theorem total {N c R : ℕ} {F : Finset (Finset ℤ)}
    (root : (c:ℤ)∈Ground N) (rn : R≤N) (law : Legal (Ground N) F)
    (ap : ∀ S∈F, IsAP S) (through : ∀ S∈F,(c:ℤ)∈S)
    (steps : ∀ S∈F,2≤Step S)
    (ends : ∀ S∈F,Low S≠(c:ℤ) ∧ (R:ℤ)≤High S) :
    (F.card:ℝ)≤(129/200:ℝ)*c*((N:ℝ)-R)+(c:ℝ)*(Harmonic c-1) := by
  have pos : 1≤c := by have := (mem_ground N _).mp root; omega
  have maps : Set.MapsTo Step F (Finset.Icc 2 c) := by
    intro S hs
    obtain ⟨_,_,p⟩ := actual_step (ap S hs)
    have le := low_spec (isAP_nonempty (ap S hs))
    have gt := lt_of_le_of_ne (le.2 _ (through S hs)) (ends S hs).1
    have low := (mem_ground N _).mp (law.1 S hs le.1)
    have b := Int.le_of_dvd (sub_pos.mpr gt) (apAt_dvd_sub p le.1 (through S hs))
    exact Finset.mem_Icc.mpr ⟨steps S hs,by omega⟩
  have each (d : ℕ) (_ : d∈Finset.Icc 2 c) :
      ((F.filter (fun S => Step S=d)).card:ℝ)≤
      (c:ℝ)*((N:ℝ)-R)*(1/(d:ℝ)^2)+(c:ℝ)*(1/(d:ℝ)) := by
    let G := F.filter (fun S => Step S=d)
    have sub : G⊆F := Finset.filter_subset _ _
    have card := rectangle (F:=G) (d:=d) root
      ⟨fun S hs => law.1 S (sub hs),fun S hs T ht => law.2 S (sub hs) T (sub ht)⟩
      (fun S hs => through S (sub hs)) (by
        intro S hs
        obtain ⟨_,p,h⟩ := actual_step (ap S (sub hs))
        exact ⟨p,by simpa only [(Finset.mem_filter.mp hs).2] using h⟩)
      (fun S hs => ends S (sub hs))
    have cardR : (G.card:ℝ)≤((c/d:ℕ):ℝ)*((((N-R)/d:ℕ):ℝ)+1) := by exact_mod_cast card
    have b := Nat.cast_div_le (α:=ℝ) (m:=N-R) (n:=d)
    rw [Nat.cast_sub rn] at b
    apply (cardR.trans (mul_le_mul (Nat.cast_div_le (α:=ℝ) (m:=c) (n:=d))
      (add_le_add_left b 1) (by positivity) (by positivity))).trans
    apply le_of_eq
    ring
  have h := Finset.sum_le_sum each
  rw [←Nat.cast_sum,←Finset.card_eq_sum_card_fiberwise maps,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,APTail208.harmonic_tail_two pos] at h
  have q := mul_le_mul_of_nonneg_left (EndpointExterior55.reciprocal_square_tail_two c)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast rn)))
  linarith only [q,h]

#print axioms total
end
end JSP233.FibreExterior
