module

public import Erdos272.Certificates.N699.CenterPrice

@[expose] public section
namespace JSP233.CenterFill
open StarCompletion PrivatePairExistence APGeometry APShadowCapacity16858 IntrinsicTriples208
open APClasses88404 APClassFrame88404 ResidueCapacity20258 ResidueJoint20258
open ProgressionLengths20258 ProgressionPartition20258 StrideQuotients20258
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

def base (b k h p : ℕ) : ℕ :=
  let n := b-1
  (∑ d∈steps, bill n k h p d)+1000000*b*n*(b-2)+6000*(99*n^2+210*n+120)

private theorem total {b k h p : ℕ} {F : Finset (Finset ℤ)}
    (hb : 62≤b) (legal : Legal (Ground b) F) (hp : p+(b+1)/2≤h)
    (long : ∀ {S : Finset ℤ}, S∈F → 2≤S.card → k<S.card) :
    6000000*(h*(∑ d∈steps,(StepAP F d).card)+(∑ S∈F,(Pool S).card)) ≤
      base b k h p+6000000*p*(StepAP F 1).card := by
  have hb1 : 1≤b := by omega
  have hb2 : 2≤b := by omega
  have one : 1∈steps := List.mem_toFinset.mpr (by decide)
  have each (d : ℕ) (hd : d∈steps) :
      6000000*((h:ℝ)*(StepAP F d).card-(beta d:ℝ)*(APShadow (StepAP F d)).card) ≤
      (bill (b-1) k h p d:ℝ)+(if d=1 then 6000000*(p:ℝ)*(StepAP F 1).card else 0) := by
    exact charge hb1 hd legal hp (fun S hs => long (subset F d hs) (card_two hs))
  have aggregate := Finset.sum_le_sum each
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_ite_eq',ite_eq_left one] at aggregate
  have cap := (Rat.cast_le (K:=ℝ)).mpr (actual_capacity hb1 legal)
  push_cast at cap
  rw [APResidual208.cast_choose_three] at cap
  apply (Nat.cast_le (α:=ℝ)).mp
  unfold base
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sum,Nat.cast_sub hb1,
    Nat.cast_sub hb2,Nat.cast_one,Nat.cast_ofNat]
  linarith only [aggregate,cap]

def grid (b k h p : ℕ) :=
  base b k h p+6000000*h*(1+compactTail (b-1) k 40 steps)

def fits (a b k h p fee : ℕ) : Prop :=
  grid b k h p+6000000*fee ≤ 6000000*h*(a*(a-1)/2+1+(a-1)/4)

instance (a b k h p fee : ℕ) : Decidable (fits a b k h p fee) := by
  unfold fits
  infer_instance

/-- The same family on the larger ground still has its original minimum
length. The endpoint target uses monotonicity in the other direction. -/
theorem upper {a b N k h p fee : ℕ} {F : Finset (Finset ℤ)}
    (lo : a≤N) (hi : N≤b) (low : 62≤a) (legal : Legal (Ground N) F)
    (valid : fits a b k h p fee) (long : ∀ {S : Finset ℤ}, S∈F → 2≤S.card → k<S.card)
    (hp : p+(b+1)/2≤h)
    (source : ∀ A : Finset (Finset ℤ), A⊆CrookedMembers F →
      h*A.card+p*(StepAP F 1).card≤(∑ S∈A,(Pool S).card)+fee) : F.card≤B N := by
  let H := CrookedMembers F
  have hsub : H⊆F := Finset.filter_subset _ _
  have padded : Legal (Ground b) F := by
    refine ⟨fun S hs y hy => ?_,legal.2⟩
    obtain ⟨l,u⟩ := (mem_ground N y).mp (legal.1 S hs hy)
    exact (mem_ground b y).mpr ⟨l,u.trans (by exact_mod_cast hi)⟩
  have mass := Finset.sum_le_sum_of_subset_of_nonneg hsub (f:=fun S => (Pool S).card)
    (fun _ _ _ => Nat.zero_le _)
  have expense := Nat.mul_le_mul_left 6000000 ((source H (Finset.Subset.refl _)).trans
      (Nat.add_le_add_right mass fee))
  have width := steps_in_ground (by omega : 62≤b)
  have aps := actual_AP_partition (k:=k) (by omega) padded steps width
    (fun d _ S hs => long (subset F d hs) (card_two hs))
  rw [←compact_tail_eq (a:=40) (by omega) width] at aps
  have split : (F.filter IsAP).card+H.card=F.card := Finset.card_filter_add_card_filter_not _
  have scaled := Nat.mul_le_mul_left (6000000*h) ((Nat.add_le_add_right aps H.card))
  rw [split] at scaled
  have cap := total (by omega) padded hp long
  have target : a*(a-1)/2+1+(a-1)/4≤B N := by
    rw [B,Nat.choose_two_right]
    have := Nat.mul_le_mul lo (Nat.sub_le_sub_right lo 1)
    omega
  have fit := valid.trans (Nat.mul_le_mul_left (6000000*h) target)
  unfold grid at fit
  apply le_of_mul_le_mul_left _ (by omega : 0<6000000*h)
  simp only [Nat.mul_add,←Nat.mul_assoc,Nat.mul_one] at scaled expense cap fit
  omega

#print axioms upper
end JSP233.CenterFill
