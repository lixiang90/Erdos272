module

public import Erdos272.Certificates.N1900.PairedUpper

@[expose] public section
namespace JSP233.MinimumWindow
open AffineWindow
open StarCompletion PrivatePairExistence APClasses88404 IntrinsicTriples208 PaddedSource20258
open FirstSparseCut20258 SparseSmall39 Density41 ResidueCapacity20258 ConcentratedCut20258
open PopulationRanges20258 PopulationBands20258
open scoped Classical BigOperators
set_option autoImplicit false

open PairedWindow (gain joint)

private theorem shift {t : ℕ} (ht : 2≤t) : ((t-2:ℕ):ℝ)=((t-1:ℕ):ℝ)-1 := by
  have h : ((t-2:ℕ):ℝ)+1=((t-1:ℕ):ℝ) := by exact_mod_cast (show t-2+1=t-1 by omega)
  linarith only [h]

private theorem castFit {z : Block} {U s h v t : ℕ} (ht : 2≤t) (e : fits z U s h v t) :
    (fixed z v:ℝ)+(slope z U s h:ℝ)*(((t-1:ℕ):ℝ)-1)≤PriceChord20258.allowance ((t-1:ℕ):ℝ) (z.price:ℝ) := by
  have convert (n x k : ℕ) (h : scaled n x k) : (k:ℝ)≤PriceChord20258.allowance (n:ℝ) (x:ℝ) := by
    have hr : 1000000*(k:ℝ)+1964000*n*x+120406*(x:ℝ)^3+138655*(n:ℝ)^3+
        99000*(n:ℝ)^2+630000*n+1000000 ≤ 387679*(n:ℝ)^2*x := by exact_mod_cast h
    unfold PriceChord20258.allowance PriceChord20258.target VariablePrice20258.bound
    nlinarith only [hr]
  have hz := convert _ _ _ e
  push_cast at hz
  rwa [shift ht] at hz

/-- In the branch where every nonsingleton exceeds the cutoff, use that
cutoff directly in the off-list progression sum. -/
def Checks (z : Block) (U fee : ℕ) : Prop :=
  161≤z.lo ∧ z.lo≤z.hi ∧ z.hi<2^16 ∧ 2≤z.lowerCut ∧
  0<z.price ∧ 387679*z.price≤138655*(3*(z.lo-1))+99000 ∧
  fits z U 0 z.price fee z.lo ∧ fits z U 0 z.price fee z.hi

instance (z : Block) (U fee : ℕ) : Decidable (Checks z U fee) := by
  unfold Checks fits scaled
  infer_instance

/-- Count the two disjoint parts of the same crooked family on its actual ground. -/
theorem upper {N v U p : ℕ} {F : Finset (Finset ℤ)} {z : Block}
    (lo : z.lo≤N) (hi : N≤z.hi)
    (legal : Legal (Ground N) F) (valid : Checks z U v)
    (long : ∀ {S : Finset ℤ}, S∈F → 2≤S.card → z.length<S.card) (hp : p+(N+1)/2≤z.price)
    (source : ∀ A : Finset (Finset ℤ), A⊆CrookedMembers F → z.price*A.card+p*(StepAP F 1).card≤(∑ S∈A,(Pool S).card)+v+gain z.price p) : F.card≤B N := by
  classical
  by_contra! counter
  obtain ⟨ground,range,cap,two,xpos,bend,left,right⟩ := valid
  let H := CrookedMembers F
  have hsub : H⊆F := Finset.filter_subset _ _
  have padded : Legal (Ground z.hi) F := by
    refine ⟨fun S hs y hy => ?_,legal.2⟩
    obtain ⟨l,u⟩ := (mem_ground N y).mp (legal.1 S hs hy)
    exact (mem_ground z.hi y).mpr ⟨l,u.trans (by exact_mod_cast hi)⟩
  have massF := Finset.sum_le_sum_of_subset_of_nonneg hsub (f:=fun S => (Pool S).card)
    (fun _ _ _ => Nat.zero_le _)
  have expense : z.price*H.card+p*(StepAP F 1).card≤(∑ S∈F,(Pool S).card)+v+gain z.price p :=
    (source H (Finset.Subset.refl _)).trans
      (Nat.add_le_add_right (Nat.add_le_add_right massF _) _)
  have width := ResidueJoint20258.steps_in_ground (by omega : 62≤z.hi)
  have aps := ProgressionPartition20258.actual_AP_partition (by omega : 1≤z.hi) padded steps width
    (fun d _ S hs => long (subset F d hs) (card_two hs))
  have eqTail : tail z=ProgressionPartition20258.offTail (z.hi-1) z.length steps :=
    StrideQuotients20258.compact_tail_eq (by omega) width
  rw [←eqTail] at aps
  have apR : ((F.filter IsAP).card:ℝ)≤1+(∑ d∈steps,((StepAP F d).card:ℝ))+(tail z:ℝ) := by exact_mod_cast aps
  have split : ((F.filter IsAP).card:ℝ)+(H.card:ℝ)=F.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=F) IsAP
  let x : ℝ := z.price
  have pos : 0<x := by dsimp only [x]; exact_mod_cast xpos
  have cost : (∑ d∈steps,((StepAP F d).card:ℝ))*x + (∑ S∈F,((Pool S).card:ℝ)) + gain z.price p ≤
      VariablePrice20258.bound ((N-1:ℕ):ℝ) x + p*((StepAP F 1).card:ℝ) := by
    exact joint (h:=z.price) (p:=p) (by omega) legal hp
  have mid := chord (n:=((N-1:ℕ):ℝ)) (by exact_mod_cast Nat.sub_le_sub_right lo 1)
    (by exact_mod_cast Nat.sub_le_sub_right hi 1) (by
      exact_mod_cast (show 387679*z.price≤138655*((z.lo-1)+(N-1)+(z.hi-1))+99000 by omega))
    (castFit (by omega) left) (castFit (by omega) right)
  rw [←shift (by omega : 2≤N)] at mid
  have target := mul_le_mul_of_nonneg_right (PriceChord20258.target_le (show 1≤N by omega)) pos.le
  have bill : x*(H.card:ℝ)+p*((StepAP F 1).card:ℝ)≤(∑ S∈F,((Pool S).card:ℝ))+v+gain z.price p := by
    dsimp only [x]; exact_mod_cast expense
  have scaled := mul_le_mul_of_nonneg_right apR pos.le
  have eqn := congrArg (fun t : ℝ => t*x) split
  unfold PriceChord20258.allowance fixed at mid
  simp only [AffineWindow.slope,rootRate,Nat.zero_le,ite_true,Nat.sub_self,
    Nat.cast_zero,zero_mul,add_zero] at mid
  push_cast at mid
  have final : (F.card:ℝ)*x≤(B N:ℝ)*x := by
    dsimp only [x] at *
    nlinarith only [mid,cost,bill,scaled,eqn,target]
  exact (not_lt_of_ge (by exact_mod_cast le_of_mul_le_mul_right final pos : F.card≤B N)) counter

#print axioms upper
end JSP233.MinimumWindow
