module

public import Erdos272.Graded.N400.GradeDirection

@[expose] public section
namespace JSP233.GradeResidue
open StarCompletion LongTerminal35 PrivatePairExistence WitnessInterval43 RestrictedWitness44
open APGeometry ResidueRoot47 GradeEscape ResiduePool46 NonIntervalAP47
open Straddling47 DenseDeletion40 OneSided47
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- For each outside point either there is already a private pair
at that point, or every third point has an AP cover with it and c.
In the latter case a closest outside point is a neighbour of c. -/
theorem outside_pair {S Ω : Finset ℤ} {c : ℤ} {k : ℕ}
    (sub : S⊆Ω) (root : c∈S) (bad : ¬IsAP S) (hit : (S∩Outside Ω c k).Nonempty) :
    ∃ Q,IntrinsicPair c S Q ∧ ¬Disjoint Q (Outside Ω c k) := by
  obtain ⟨p,hp,least⟩ := Finset.exists_min_image _ (Distance c) hit
  obtain ⟨hs,ho⟩ := Finset.mem_inter.mp hp
  have away := (Finset.mem_filter.mp ho).2
  have ne : p≠c := by rintro rfl; exact away (by simp)
  suffices h : ∃ z,IntrinsicPair c S {p,z} by
    obtain ⟨z,hz⟩ := h
    exact ⟨_,hz,fun dis => Finset.disjoint_left.mp dis (by simp) ho⟩
  by_contra none
  have no : ∀ z, ¬IntrinsicPair c S {p,z} := fun z h => none ⟨z,h⟩
  have cover := all_covered_of_no_witness_at root hs ne no
  have first (x) (hx : x∈S) (nx : x≠c) : Distance c p≤Distance c x := by
    obtain ⟨A,ap,inside,inc⟩ := cover x hx
    have ca : c∈A := inside (by simp)
    have pa : p∈A := inside (by simp)
    have xa : x∈A := inside (by simp)
    obtain ⟨d,pos,step⟩ := actual_AP_positive_step ap ca
    have div (z) (hz : z∈A) : (d:ℤ)∣z-c := by
      obtain ⟨_,_,_,mem⟩ := step
      exact ((mem z).mp hz).2.2
    have lt := Int.le_of_dvd (by omega : 0<max c p-min c p)
      (show (d:ℤ)∣max c p-min c p by
        cases le_total c p with
        | inl h => simpa only [max_eq_right h,min_eq_left h] using div p pa
        | inr h => simpa only [max_eq_left h,min_eq_right h,neg_sub] using dvd_neg.mpr (div p pa))
    have dh : ¬(k:ℤ)∣d := fun e => away (dvd_trans e (div p pa))
    let y := if c<p then c+(d:ℤ) else c-d
    have seg : y∈Segment c p d := by
      apply Finset.mem_filter.mpr
      unfold y; split <;> constructor
      all_goals first | apply Finset.mem_Icc.mpr; omega | simp
    have hy := inc (actual_segment_subset_AP step ca pa seg)
    have out : y∈Outside Ω c k := by
      refine Finset.mem_filter.mpr ⟨sub hy,?_⟩
      unfold y; split <;> simpa using dh
    have sm := least y (Finset.mem_inter.mpr ⟨hy,out⟩)
    have dx := Nat.le_of_dvd (show 0<Distance c x from Int.natAbs_pos.mpr (sub_ne_zero.mpr nx))
      ((nat_divides_distance_iff d c x).mpr (div x xa))
    unfold Distance at sm dx ⊢
    unfold y at sm
    split at sm <;> omega
  rcases lt_or_gt_of_ne ne with l|r
  · apply none
    exact actual_left_neighbor_witness root bad hs l (by
      intro y hy yl
      have h := first y hy yl.ne
      unfold Distance at h
      omega)
  apply none
  exact actual_right_neighbor_witness root bad hs r (by
    intro y hy yr
    have h := first y hy yr.ne'
    unfold Distance at h
    omega)

theorem rooted {N k : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (law : Legal (Ground N) F) (root : Rooted F c)
    (hit : ∀ S∈F,(S∩Outside (Ground N) c k).Nonempty) :
    F.card≤(MeetingPool (Ground N) c (Outside (Ground N) c k)).card+2*N :=
  actual_good_rooted_residue_count law root hit
    (fun S hs bad => outside_pair (law.1 S hs) (root S hs) bad (hit S hs))

/-- When all the avoiding members cross c with step two, the
usual parity estimate requires no exceptional family. -/
theorem parity {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (law : Legal (Ground N) F) (through : ∀ S∈F,¬IsAP S → c∈S)
    (cross : ∀ S∈F,c∉S → StraddlesRoot c S)
    (small : ¬LargeStepAvoider F c) (has : ∃ S∈F,c∉S) :
    16*F.card≤7*N^2+16*(3*N+1) := by
  obtain ⟨data,other⟩ := actual_no_large_step_budget law through cross small
  obtain ⟨P,hp,out⟩ := has
  have side := (data P (Finset.mem_filter.mpr ⟨hp,out⟩)).2.2
  let R := RootPart F c
  have sub : R⊆F := Finset.filter_subset _ _
  have leg : Legal (Ground N) R :=
    ⟨fun S hs => law.1 S (sub hs),fun S hs U hu => law.2 S (sub hs) U (sub hu)⟩
  have root : Rooted R c := fun S hs => (Finset.mem_filter.mp hs).2
  have off : Outside (Ground N) c 2=OppositeParity N c := by
    ext; simp only [Outside,OppositeParity,Finset.mem_filter,Nat.cast_ofNat]
  have hit : ∀ S∈R,(S∩Outside (Ground N) c 2).Nonempty := by
    rw [off]
    intro S hs
    obtain ⟨x,hx⟩ := isAP_nonempty (law.2 S (sub hs) P hp (fun e => out (e ▸ root S hs)))
    exact ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,side (Finset.mem_inter.mp hx).2⟩⟩
  have bound := rooted leg root hit
  rw [off] at bound
  have a : (R.card:ℝ)≤(MeetingPool (Ground N) c (OppositeParity N c)).card+2*(N:ℝ) :=
    by exact_mod_cast bound
  unfold MeetingPool at a
  have part : (R.card:ℝ)+(Avoiders F c).card=F.card := by
    exact_mod_cast root_avoider_card_partition F c
  exact_mod_cast (show 16*(F.card:ℝ)≤7*(N:ℝ)^2+16*(3*(N:ℝ)+1) by
    linarith only [a,part,other,actual_opposite_parity_pool N c])

end JSP233.GradeResidue
