module

public import Erdos272.Graded.N400.GradeResidue
public import Erdos272.Capacity.BudgetLoss31

@[expose] public section
namespace JSP233.GradeResidue
open StarCompletion PrivatePairExistence APGeometry CrossLine30 JointResources31
open StarResources30 WitnessInterval43 LongTerminal35 RestrictedWitness44 ResidueRoot47
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {N k : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}

/-- Use the three disjoint subsets of the meeting pool in
ResidueRoot47.actual_good_rooted_residue_count, retaining the cardinality
of the AP resource pool instead of paying one unit per active step. -/
private theorem restricted (hF : Legal (Ground N) F) (hroot : Rooted F c)
    (hmet : ∀ S∈F,(S∩Outside (Ground N) c k).Nonempty) :
    (CrookedMembers F).card+(APTriples F).card+(APResourcePool c (APLarge F)).card≤
      (MeetingPool (Ground N) c (Outside (Ground N) c k)).card := by
  let C := CrookedMembers F
  let X := {S // S∈C}
  have hparam : ∀ S:X,∃ Q,IntrinsicPair c S.val Q ∧ ¬Disjoint Q (Outside (Ground N) c k) := by
    intro S
    obtain ⟨hSF,hbad⟩ := Finset.mem_filter.mp S.property
    exact outside_pair (hF.1 _ hSF) (hroot _ hSF) hbad (hmet _ hSF)
  choose Q hQ hQP using hparam
  let W := (Finset.univ:Finset X).image Q
  let T := TriplePairs c F
  let A := APResourcePool c (APLarge F)
  let P := Outside (Ground N) c k
  let Pool := MeetingPool (Ground N) c P
  have hSF : ∀ S:X,S.val∈F := fun S=>(Finset.mem_filter.mp S.property).1
  have hQi : Function.Injective Q := by
    intro S U he
    apply Subtype.ext
    exact actual_intrinsic_member_eq hF (hSF S) (hSF U) (hroot S.val (hSF S))
      (hroot U.val (hSF U)) (hQ S) (by rw [he];exact (hQ U).2.2.1)
  have hWC : W.card=C.card := by
    simp only [W,Finset.card_image_of_injective _ hQi,Finset.card_univ,X,Fintype.card_coe]
  have hWpool : W⊆Pool := by
    intro q hq
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨
      fun x hx=>Finset.mem_erase.mpr ⟨fun he=>(hQ S).2.1 (he ▸ hx),
        hF.1 S.val (hSF S) ((hQ S).2.2.1 hx)⟩,(hQ S).1⟩,hQP S⟩
  have hTpool : T⊆Pool := by
    intro q hq
    have hqU := (triplePair_properties c (Ground N) F hF hroot hq).1
    refine Finset.mem_filter.mpr ⟨hqU,?_⟩
    obtain ⟨S,hST,rfl⟩ := Finset.mem_image.mp hq
    have hS := (Finset.mem_filter.mp hST).1
    obtain ⟨x,hx⟩ := hmet S hS
    obtain ⟨hxS,hxP⟩ := Finset.mem_inter.mp hx
    have hxc : x≠c := by
      intro he
      have hh := (Finset.mem_filter.mp hxP).2
      apply hh
      simp [he]
    intro hd
    exact Finset.disjoint_left.mp hd (Finset.mem_erase.mpr ⟨hxc,hxS⟩) hxP
  have hApool : A⊆Pool := actual_AP_pool_meets_outside hF.1 hroot hmet
  have hWT : Disjoint W T := by
    apply Finset.disjoint_left.mpr
    intro q hqW hqT
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hqW
    exact intrinsic_insert_not_AP (hroot S.val (hSF S)) (hQ S)
      (triplePair_properties c (Ground N) F hF hroot hqT).2
  have hWA : Disjoint W A := by
    apply Finset.disjoint_left.mpr
    intro q hqW hqA
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hqW
    obtain ⟨_,_,_,U,hU,hQU⟩ := all_pool_members c (APLarge F) (trueStep c) hqA
    obtain ⟨hUF,hAP,_hsize⟩ := Finset.mem_filter.mp hU
    exact witness_pair_not_subset_AP_member hF (hSF S) hUF (hroot S.val (hSF S))
      (hroot U hUF) (Finset.mem_filter.mp S.property).2 hAP (hQ S) hQU
  have hTA : Disjoint T A := by
    apply Finset.disjoint_left.mpr
    intro q hqT hqA
    exact (all_pool_members c (APLarge F) (trueStep c) hqA).2.2.1
      (triplePair_properties c (Ground N) F hF hroot hqT).2
  have hUsub : W∪T∪A⊆Pool := Finset.union_subset (Finset.union_subset hWpool hTpool) hApool
  have hUdis : Disjoint (W∪T) A := Finset.disjoint_union_left.mpr ⟨hWA,hTA⟩
  have hpool := Finset.card_le_card hUsub
  rw [Finset.card_union_of_disjoint hUdis,Finset.card_union_of_disjoint hWT,hWC,
    triplePairs_card c F hroot] at hpool
  exact hpool

private theorem inside :
    N/k-1 ≤ ((Ground N).erase c \ Outside (Ground N) c k).card := by
  by_cases pos : k=0
  · simp [pos]
  have pk : (0:ℤ)<k := by omega
  let r := (c-1)%(k:ℤ)+1
  let f := fun i : ℕ => r+k*(i:ℤ)
  have inj : Function.Injective f := by
    intro i j eq
    exact_mod_cast mul_left_cancel₀ pk.ne' (add_left_cancel eq : (k:ℤ)*i=k*j)
  let A := (Finset.range (N/k)).image f
  have size : A.card=N/k := by rw [Finset.card_image_of_injective _ inj,Finset.card_range]
  have sub : A.erase c⊆(Ground N).erase c \ Outside (Ground N) c k := by
    intro x hx
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have mul : (k:ℤ)*(i+1)≤N := by
      rw [mul_comm]
      exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0<k)).mp (Finset.mem_range.mp hi)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ne,(mem_ground _ _).mpr ?_⟩,?_⟩
    · have := Int.emod_nonneg (c-1) pk.ne'
      have := Int.emod_lt_of_pos (c-1) pk
      have := mul_nonneg pk.le (Int.natCast_nonneg i)
      rw [mul_add,mul_one] at mul
      unfold f r
      omega
    intro off
    apply (Finset.mem_filter.mp off).2
    refine ⟨(i:ℤ)-(c-1)/(k:ℤ),?_⟩
    unfold f r
    rw [mul_sub]
    linarith only [Int.emod_add_mul_ediv (c-1) (k:ℤ)]
  have bound := Finset.card_le_card sub
  rw [←size]
  by_cases mem : c∈A
  · rwa [Finset.card_erase_of_mem mem] at bound
  rw [Finset.erase_eq_of_notMem mem] at bound
  exact (Nat.sub_le _ _).trans bound

/-- k=0 pays no residue penalty and expresses the ordinary pair bound. -/
theorem penalty (hc : c∈Ground N) (law : Legal (Ground N) F)
    (hit : ∀ S∈RootPart F c,(S∩Outside (Ground N) c k).Nonempty) :
    F.card+(APResourcePool c (APLarge (RootPart F c))).card+(N/k-1).choose 2 ≤
      (Avoiders F c).card+(CommonKernel (Ground N) F c).card+(N-1).choose 2+
        (APLarge (RootPart F c)).card := by
  have cap := restricted (rootPart_legal c _ F law) (rootPart_rooted c F) hit
  have supply := MeetingPool46.actual_meeting_pairs_card_add ((Ground N).erase c)
    (Outside (Ground N) c k)
  rw [Finset.card_erase_of_mem hc,ground_card] at supply
  have left := Nat.choose_le_choose 2 (inside (N:=N) (c:=c) (k:=k))
  unfold MeetingPool at cap
  have p := family_partition (RootPart F c)
  have q := root_small_card_le_kernel c _ F law
  have r := root_avoider_card_partition F c
  omega

theorem lower (N k : ℕ) :
    ((N:ℝ)*(1/(k:ℝ)))^2/2-(5/2)*(N:ℝ)*(1/(k:ℝ)) ≤ ((N/k-1).choose 2:ℕ) := by
  rw [←mul_div_assoc,mul_one]
  rw [Nat.cast_choose_two]
  let d : ℝ := ((N/k-1:ℕ):ℝ)
  have bound : (N:ℝ)/k≤d+2 := by
    by_cases zero : k=0
    · simp [zero,d]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<k)).mpr
    have ne : N<(N/k+1)*k := (Nat.div_lt_iff_lt_mul (by omega : 0<k)).mp (by omega)
    unfold d
    exact_mod_cast ne.le.trans (Nat.mul_le_mul_right _ (by omega : N/k+1≤N/k-1+2))
  have p : 0≤(N:ℝ)/k := by positivity
  have q : 0≤d := Nat.cast_nonneg _
  have h : 0≤d*(d-1) := by
    by_cases z : N/k-1=0
    · simp [d,z]
    exact mul_nonneg q (sub_nonneg.mpr (by unfold d; exact_mod_cast (show 1≤N/k-1 by omega)))
  rw [mul_assoc (5/2:ℝ),←mul_div_assoc,mul_one]
  rcases le_total ((N:ℝ)/k) 5 with a|a
  · linarith only [h,mul_nonneg p (sub_nonneg.mpr a)]
  linarith only [mul_nonneg (sub_nonneg.mpr bound) (show 0≤d+(N:ℝ)/k-3 by linarith only [a,q])]

end
end JSP233.GradeResidue
