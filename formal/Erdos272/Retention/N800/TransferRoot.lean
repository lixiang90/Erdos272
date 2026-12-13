module

public import Erdos272.Counting.N19227.FiniteCuts19227
public import Erdos272.Counting.N900.ReachShadow
public import Erdos272.Counting.N1120.JointShadow

@[expose] public section
namespace JSP233.TransferRoot
open StarCompletion APGeometry APCount41 DenseDeletion40
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

open PrivatePairExistence IntrinsicTriples208 SourceBridge208 PureSource208
open MixedCore200000 CoreUnionSource200000

open Width1360Window (grid)
set_option maxRecDepth 32000
set_option maxHeartbeats 2700000

private def Valid (a b : ℕ) : Prop :=
  800≤a ∧ b≤849 ∧ grid b 1 666 0 + 600*666*814*(b*b) <
    6000000*666*(a*(a-1)/2+1+(a-1)/4)

private instance (a b : ℕ) : Decidable (Valid a b) := by unfold Valid; infer_instance

private def good : ℕ → List ℕ → Bool
  | j,[] => decide (850≤j)
  | j,b::bs => decide (Valid j b) && good (b+1) bs

private theorem cover {j N : ℕ} (lo : j≤N) (hi : N<850) (bs : List ℕ)
    (ok : good j bs=true) : ∃ a b, a≤N ∧ N≤b ∧ Valid a b := by
  induction bs generalizing j with
  | nil => simp only [good,decide_eq_true_eq] at ok; omega
  | cons b bs ih =>
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases stop : N≤b
    · exact ⟨j,b,lo,stop,ok.1⟩
    exact ih (by omega) ok.2

private theorem interval {N : ℕ} (lo : 800≤N) (hi : N<850) :
    ∃ a b, a≤N ∧ N≤b ∧ Valid a b :=
  cover lo hi [800,802,804,806,808,810,812,814,816,818,820,822,824,826,828,830,832,834,836,837,839,840,841,842,843,844,845,846,847,848,849] (by decide +kernel)

/-- Every member missing the retained root is large, including progressions
in the original family. The same multiplier pays all crooked avoiders. -/
theorem actual_omitter_size {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 800 ≤ N) (hi : N < 850) (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S) (hT : T ∈ F) (miss : c ∉ T) :
    8500*N < 100000*T.card := by
  by_contra h
  have small : 100000*T.card ≤ 8500*N := by omega
  let H := CrookedMembers F
  let A := H.filter (fun S => c ∉ S)
  have sub : H ⊆ F := Finset.filter_subset _ _
  have Asub : A ⊆ F := (Finset.filter_subset _ _).trans sub
  have paid (S : Finset ℤ) (hS : S ∈ A) : 666 ≤ (Pool S).card := by
    obtain ⟨hSH,hc⟩ := Finset.mem_filter.mp hS
    have bad : ¬IsAP S := (Finset.mem_filter.mp hSH).2
    have del : S ∈ Deleted N 12 F := by
      by_contra outside
      exact hc (root S (Finset.mem_sdiff.mpr ⟨sub hSH,outside⟩) bad)
    have dense := (Finset.mem_filter.mp del).2.2
    have h := UniformCardPool20258.pool_floor (by omega : N≤2^18) (hF.1 S (Asub hS))
      bad (by decide : 4≤60) (by decide) (by omega) (by decide +kernel : 945≤UniformNumeric84364.value 60)
    omega
  have mass : A.card*666 ≤ ∑ S ∈ F, (Pool S).card := calc
    _ = ∑ _S ∈ A, (666:ℕ) := by simp
    _ ≤ ∑ S ∈ A, (Pool S).card := Finset.sum_le_sum paid
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Asub (fun _ _ _ => by positivity)
  have np : (0 : ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) hF hT miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have sr : 100000*(T.card : ℝ) ≤ 8500*N := by exact_mod_cast small
  have sq := mul_nonneg (show 0 ≤ 8500*(N : ℝ)/100000-T.card by linarith only [sr])
    (show 0 ≤ (N : ℝ)-(8500*N/100000+T.card)/2 by linarith only [sr,np])
  have rootCap : ((RootPart H c).card : ℝ) ≤ (8500/100000-(8500/100000)^2/2)*(N : ℝ)^2 := by
    change ((RootPart (CrookedMembers F) c).card : ℝ) ≤ _
    nlinarith only [quad,sq,Nat.cast_nonneg (α := ℝ) T.card]
  have part : (RootPart H c).card+A.card=H.card := Finset.card_filter_add_card_filter_not _
  obtain ⟨a,b,l,r,valid⟩ := interval lo hi
  have joint := ReachShadow.aggregate l r (le_trans (by decide : 200≤800) valid.1) (le_trans valid.2.1 (by decide : 849≤999)) 666 (by decide) hF near
  have cap : 10000*(RootPart H c).card ≤ 814*(b*b) := by
    have rb : (N:ℝ)≤b := by exact_mod_cast r
    have sqb := pow_le_pow_left₀ np.le rb 2
    exact_mod_cast (show 10000*((RootPart H c).card:ℝ)≤814*((b:ℝ)*b) by
      nlinarith only [rootCap,sqb,sq_nonneg (N:ℝ)])
  have bill := valid.2.2
  change (RootPart H c).card + A.card = (CrookedMembers F).card at part
  omega

/-- The size of an actual progression omitting the root bounds its spacing. -/
theorem actual_step_le_eleven {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {S : Finset ℤ}
    (lo : 800 ≤ N) (hi : N < 850) (legal : Legal (Ground N) F) (near : B N ≤ F.card)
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
end JSP233.TransferRoot
