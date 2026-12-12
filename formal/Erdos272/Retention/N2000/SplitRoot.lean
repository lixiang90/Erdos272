module

public import Erdos272.Counting.N2100.ExclusivePool

@[expose] public section
namespace JSP233.SplitRoot
open StarCompletion APGeometry APCount41 DenseDeletion40
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

open PrivatePairExistence IntrinsicTriples208 SourceBridge208 PureSource208
open MixedCore200000 CoreUnionSource200000

/-- Every member missing the retained root is large, including progressions
in the original family. The same multiplier pays all crooked avoiders. -/
theorem actual_omitter_size {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 2000 ≤ N) (hi : N < 2^12) (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S) (hT : T ∈ F) (miss : c ∉ T) :
    85*N < 1000*T.card := by
  by_contra h
  have small : 1000*T.card ≤ 85*N := by omega
  let H := CrookedMembers F
  let A := H.filter (fun S => c ∉ S)
  have sub : H ⊆ F := Finset.filter_subset _ _
  have Asub : A ⊆ F := (Finset.filter_subset _ _).trans sub
  have paid (S : Finset ℤ) (hS : S ∈ A) : (5*(N : ℝ))/6 ≤ (Pool S).card := by
    obtain ⟨hSH,hc⟩ := Finset.mem_filter.mp hS
    have bad : ¬IsAP S := (Finset.mem_filter.mp hSH).2
    have del : S ∈ Deleted N 12 F := by
      by_contra outside
      exact hc (root S (Finset.mem_sdiff.mpr ⟨sub hSH,outside⟩) bad)
    have dense := (Finset.mem_filter.mp del).2.2
    have two : 2≤S.card := by omega
    by_cases many : 60≤Defect S
    · have n' : (N:ℝ)≤4096 := by exact_mod_cast hi.le
      have h := (DensePool158375.physical_quadratic (s:=S.card) (e:=60)
        (by omega)).trans (actual_source_of_defect two many)
      have r : (60:ℝ)*61≤(Pool S).card := by exact_mod_cast h
      linarith only [r,n']
    let a := MaxAPSize S
    have sz : a≤S.card := maxAPSize_le_card S
    have eq : a+Defect S=S.card := by unfold Defect;dsimp [a] at *;omega
    have ha : (108:ℝ)≤a := by exact_mod_cast (show 108≤a by omega)
    have sn : S.card≤N := by simpa only [ground_card] using Finset.card_le_card (hF.1 S (sub hSH))
    have max : a≤2^12 := by omega
    have u : 27*(a:ℝ)^2/100-15*a/4≤UnitBound a := by
      convert AnalyticCore180000.unit_quadratic
        (PrimeReciprocal180000.prime_reciprocal_half max (by decide : 1≤12)) using 1
      push_cast; ring
    have paid : UnitBound a ≤ (Pool S).card :=
      (show UnitBound a ≤ Defect S*UnitBound a by
        simpa only [one_mul] using Nat.mul_le_mul_right (UnitBound a) (crooked_defect_positive two bad)).trans
          (actual_union_core_source two)
    have p : (UnitBound a:ℝ)≤(Pool S).card := by exact_mod_cast paid
    have smallN : (N:ℝ)≤12*(a+60) := by exact_mod_cast (show N≤12*(a+60) by omega)
    linarith only [p,u,ha,smallN,sq_nonneg ((a:ℝ)-108)]
  have mass : (A.card : ℝ)*(5*N/6 : ℝ) ≤ ∑ S ∈ F, ((Pool S).card : ℝ) := calc
    _ = ∑ _S ∈ A, (5*(N : ℝ)/6) := by simp
    _ ≤ ∑ S ∈ A, ((Pool S).card : ℝ) := Finset.sum_le_sum paid
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Asub (fun _ _ _ => by positivity)
  have nlo : (2000 : ℝ) ≤ N := by exact_mod_cast lo
  have np : (0 : ℝ) < N := by linarith
  let g : ℝ := 1/(5*(N : ℝ))
  have rate : 6*g*(5*(N : ℝ)/6)=1 := by dsimp [g]; field_simp
  have cost := mul_le_mul_of_nonneg_left mass (show 0 ≤ 6*g by dsimp [g]; positivity)
  have scale := congrArg (fun v : ℝ => v*A.card) rate
  have joint := LargeOmitter20258.actual_joint (by omega : 1000 ≤ N) (by omega) hF
  change _+6*g*_ ≤ _ at joint
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) hF hT miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have sr : 1000*(T.card : ℝ) ≤ 85*N := by exact_mod_cast small
  have sq := mul_nonneg (show 0 ≤ 85*(N : ℝ)/1000-T.card by linarith only [sr])
    (show 0 ≤ (N : ℝ)-(85*N/1000+T.card)/2 by linarith only [sr,np])
  have rootCap : ((RootPart H c).card : ℝ) ≤ (85/1000-(85/1000)^2/2)*(N : ℝ)^2 := by
    change ((RootPart (CrookedMembers F) c).card : ℝ) ≤ _
    nlinarith only [quad,sq,Nat.cast_nonneg (α := ℝ) T.card]
  have part : (RootPart H c).card+A.card=H.card := Finset.card_filter_add_card_filter_not _
  have allPart : (F.filter IsAP).card+H.card=F.card := Finset.card_filter_add_card_filter_not _
  have partR : ((RootPart H c).card : ℝ)+A.card=H.card := by exact_mod_cast part
  have totalR : ((F.filter IsAP).card : ℝ)+H.card=F.card := by exact_mod_cast allPart
  have lower : (N.choose 2 : ℝ) ≤ F.card := by
    exact_mod_cast (show N.choose 2 ≤ F.card by unfold B at near; omega)
  rw [Nat.cast_choose_two] at lower
  have gap := mul_le_mul_of_nonneg_right nlo np.le
  nlinarith only [joint,cost,scale,rootCap,partR,totalR,lower,gap,np]

/-- The size of an actual progression omitting the root bounds its spacing. -/
theorem actual_step_le_eleven {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {S : Finset ℤ}
    (lo : 2000 ≤ N) (hi : N < 2^12) (legal : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ U ∈ Retained N 12 F, ¬IsAP U → c ∈ U)
    (hS : S ∈ F) (ap : IsAP S) (miss : c ∉ S) : Step S ≤ 11 := by
  have large := actual_omitter_size lo hi legal near root hS miss
  have ne := isAP_nonempty ap
  have sub := legal.1 S hS
  have low := (mem_ground N _).mp (sub (low_spec ne).1)
  have high := (mem_ground N _).mp (sub (high_spec ne).1)
  have span := (ShortAP208.actual_root_position sub ap (by omega) (low_spec ne).1).2.2.2
  by_contra h
  have twelve : (12 : ℤ) ≤ Step S := by exact_mod_cast (by omega : 12 ≤ Step S)
  have bound := mul_le_mul_of_nonneg_left twelve (Int.natCast_nonneg (S.card-1))
  omega

#print axioms actual_omitter_size
end
end JSP233.SplitRoot
