module

public import Erdos272.Counting.N1264.SymmetricPool
public import Erdos272.Counting.N1600.SpikeShadow

@[expose] public section
namespace JSP233.SymmetricRoot
open StarCompletion APGeometry APCount41 DenseDeletion40
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

open PrivatePairExistence IntrinsicTriples208 SourceBridge208 PureSource208
open MixedCore200000 CoreUnionSource200000

/-- Every member missing the retained root is large, including progressions
in the original family. The same multiplier pays all crooked avoiders. -/
theorem actual_omitter_size {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 1264 ≤ N) (hi : N < 2^11) (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S) (hT : T ∈ F) (miss : c ∉ T) :
    842*N < 10000*T.card := by
  by_contra h
  have small : 10000*T.card ≤ 842*N := by omega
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
    have big : 106≤S.card := by omega
    have h := SymmetricAvoiders.pool_margin (by omega : N ≤ 2^11) (hF.1 S (Asub hS)) bad big
    have sr : (106:ℝ)≤S.card := by exact_mod_cast big
    have n : (N:ℝ)≤12*S.card := by exact_mod_cast (show N≤12*S.card by omega)
    nlinarith only [h,sr,n,sq_nonneg ((S.card:ℝ)-106)]
  have mass : (A.card : ℝ)*(5*N/6 : ℝ) ≤ ∑ S ∈ F, ((Pool S).card : ℝ) := calc
    _ = ∑ _S ∈ A, (5*(N : ℝ)/6) := by simp
    _ ≤ ∑ S ∈ A, ((Pool S).card : ℝ) := Finset.sum_le_sum paid
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Asub (fun _ _ _ => by positivity)
  have nlo : (1264 : ℝ) ≤ N := by exact_mod_cast lo
  have np : (0 : ℝ) < N := by linarith
  let g : ℝ := 1/(5*(N : ℝ))
  have rate : 6*g*(5*(N : ℝ)/6)=1 := by dsimp [g]; field_simp
  have cost := mul_le_mul_of_nonneg_left mass (show 0 ≤ 6*g by dsimp [g]; positivity)
  have scale := congrArg (fun v : ℝ => v*A.card) rate
  have raw := SpikeShadow.actual (by omega : 1000 ≤ N) hi (by norm_num : (3:ℝ)≤5) hF
  have coeff : SieveConstants88404.Alpha 1/5+(5 : ℝ)^2/(432*(SieveConstants88404.Alpha 1)^2) ≤ 250001/1000000 := by
    rw [SieveConstants88404.alpha_one]; norm_num
  have joint : ((F.filter IsAP).card : ℝ)+6*g*(∑ S ∈ F, ((Pool S).card : ℝ)) ≤
      (129/800+250001/1000000 : ℝ)*(N : ℝ)^2+9*N := by
    dsimp only [g]
    linarith only [raw,mul_le_mul_of_nonneg_right coeff (sq_nonneg (N:ℝ)),np]
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) hF hT miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have sr : 10000*(T.card : ℝ) ≤ 842*N := by exact_mod_cast small
  have sq := mul_nonneg (show 0 ≤ 842*(N : ℝ)/10000-T.card by linarith only [sr])
    (show 0 ≤ (N : ℝ)-(842*N/10000+T.card)/2 by linarith only [sr,np])
  have rootCap : ((RootPart H c).card : ℝ) ≤ (842/10000-(842/10000)^2/2)*(N : ℝ)^2 := by
    change ((RootPart (CrookedMembers F) c).card : ℝ) ≤ _
    nlinarith only [quad,sq,Nat.cast_nonneg (α := ℝ) T.card]
  have part : (RootPart H c).card+A.card=H.card := Finset.card_filter_add_card_filter_not _
  have allPart : (F.filter IsAP).card+H.card=F.card := Finset.card_filter_add_card_filter_not _
  have partR : ((RootPart H c).card : ℝ)+A.card=H.card := by exact_mod_cast part
  have totalR : ((F.filter IsAP).card : ℝ)+H.card=F.card := by exact_mod_cast allPart
  have lower := RawEndpoint113.original_quarter_card_lower (by omega : 1≤N) near
  have gap := mul_le_mul_of_nonneg_right nlo np.le
  nlinarith only [joint,cost,scale,rootCap,partR,totalR,lower,gap,np]

/-- The size of an actual progression omitting the root bounds its spacing. -/
theorem actual_step_le_eleven {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {S : Finset ℤ}
    (lo : 1264 ≤ N) (hi : N < 2^11) (legal : Legal (Ground N) F) (near : B N ≤ F.card)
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
end JSP233.SymmetricRoot
