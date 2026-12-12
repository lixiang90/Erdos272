module

public import Erdos272.Counting.N19016.AffineWindow
public import Erdos272.Counting.N4000.IntervalCount

@[expose] public section
namespace JSP233.IntervalWindow
open AffineWindow
open StarCompletion PrivatePairExistence APClasses88404 IntrinsicTriples208 PaddedSource20258
open FirstSparseCut20258 SparseSmall39 Density41 ResidueCapacity20258 ConcentratedCut20258
open PopulationRanges20258 PopulationBands20258
open scoped Classical BigOperators
set_option autoImplicit false

noncomputable def award (F : Finset (Finset ℤ)) := if Long F then 0 else (470000000:ℕ)

/-- Without a long interval, lower the common price by 656 and return
the difference using the triangular bound on unit-step intervals. -/
theorem joint {N : ℕ} {F : Finset (Finset ℤ)} (lo : 62≤N) (hi : N≤5000)
    (law : Legal (Ground N) F) :
    (∑ d∈steps,((StepAP F d).card:ℝ))*3280 + (∑ S∈F,((Pool S).card:ℝ)) + award F ≤
      VariablePrice20258.bound ((N-1:ℕ):ℝ) 3280 := by
  by_cases long : Long F
  · simp only [award,ite_eq_left long,Nat.cast_zero,add_zero]
    exact VariablePrice20258.actual lo (by norm_num) (by
      have up : ((N-1:ℕ):ℝ)≤5000 := by exact_mod_cast (show N-1≤5000 by omega)
      linarith only [up]) law
  have upper : ((N-1:ℕ):ℝ)≤5000 := by exact_mod_cast (show N-1≤5000 by omega)
  have price := VariablePrice20258.actual (x:=2624) lo (by norm_num) (by linarith only [upper]) law
  have cap := selected (by omega) law long
  simp only [award,ite_eq_right long,Nat.cast_ofNat]
  unfold VariablePrice20258.bound at price ⊢
  nlinarith only [price,cap]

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

/-- Count the two disjoint parts of the same crooked family on its actual ground. -/
theorem upper {N m v L U : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ} {z : Block}
    (lo : z.lo≤N) (hi : N≤z.hi) (lc : z.lowerCut≤m) (uc : m≤z.upperCut)
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (valid : Valid z L U 0 z.price v)
    (many : L*(N-2)<(CrookedMembers F).card) (height : z.price=3280) (topN : N≤5000)
    (source : ∀ A : Finset (Finset ℤ), A⊆CrookedMembers F → z.price*A.card≤(∑ S∈A,(Pool S).card)+v+award F) : F.card≤B N := by
  classical
  by_contra! counter
  obtain ⟨ground,range,cap,two,length,minima,four,top,xpos,covered,span,bend,left,right⟩ := valid
  have sparse := cut.sparse
  let H := CrookedMembers F
  have hsub : H⊆F := Finset.filter_subset _ _
  have padded : Legal (Ground z.hi) F := by
    refine ⟨fun S hs y hy => ?_,legal.2⟩
    obtain ⟨l,u⟩ := (mem_ground N y).mp (legal.1 S hs hy)
    exact (mem_ground z.hi y).mpr ⟨l,u.trans (by exact_mod_cast hi)⟩
  have long {S : Finset ℤ} (hs : S∈F) (sz : 2≤S.card) : z.length<S.card := by
    by_contra! short
    have prod := Nat.mul_le_mul (Nat.sub_le_sub_right uc 1) short
    rcases length with one|cheap|dense
    · omega
    · have due := (Nat.mul_le_mul_left 5000 (Nat.add_le_add_right prod 17)).trans
        (cheap.trans (Nat.mul_le_mul_left 443 lo))
      exact (not_lt_of_ge (FortyFourFamily20258.of_member (by omega) (by omega) legal hs cut.crooked due)) counter
    · have bound := TwoTransversals20258.actual_member (by omega : 2≤N) (by omega : m+1≤N)
        legal hs (Finset.card_pos.mp (by omega)) cut.crooked
      exact (not_le_of_gt many) (bound.trans (Nat.mul_le_mul_right _ ((Nat.add_le_add_right prod 1).trans dense)))
  have massF := Finset.sum_le_sum_of_subset_of_nonneg hsub (f:=fun S => (Pool S).card)
    (fun _ _ _ => Nat.zero_le _)
  have expense : z.price*H.card≤(∑ S∈F,(Pool S).card)+v+award F :=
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
  have cost : (∑ d∈steps,((StepAP F d).card:ℝ))*x + (∑ S∈F,((Pool S).card:ℝ)) + award F ≤
      VariablePrice20258.bound ((N-1:ℕ):ℝ) x := by
    dsimp only [x]; rw [height,Nat.cast_ofNat]; exact joint (by omega) topN legal
  have mid := chord (n:=((N-1:ℕ):ℝ)) (by exact_mod_cast Nat.sub_le_sub_right lo 1)
    (by exact_mod_cast Nat.sub_le_sub_right hi 1) (by
      exact_mod_cast (show 387679*z.price≤138655*((z.lo-1)+(N-1)+(z.hi-1))+99000 by omega))
    (castFit (by omega) left) (castFit (by omega) right)
  rw [←shift (by omega : 2≤N)] at mid
  have target := mul_le_mul_of_nonneg_right (PriceChord20258.target_le (show 1≤N by omega)) pos.le
  have bill : x*(H.card:ℝ)≤(∑ S∈F,((Pool S).card:ℝ))+v+award F := by
    dsimp only [x]; exact_mod_cast expense
  have scaled := mul_le_mul_of_nonneg_right apR pos.le
  have eqn := congrArg (fun t : ℝ => t*x) split
  unfold PriceChord20258.allowance fixed at mid
  simp only [AffineWindow.slope,rootRate,Nat.zero_le,ite_true,Nat.zero_mul,Nat.sub_self,Nat.add_zero,
    Nat.cast_zero,zero_mul,add_zero] at mid
  push_cast at mid
  have final : (F.card:ℝ)*x≤(B N:ℝ)*x := by
    dsimp only [x] at *
    nlinarith only [mid,cost,bill,scaled,eqn,target]
  exact (not_lt_of_ge (by exact_mod_cast le_of_mul_le_mul_right final pos : F.card≤B N)) counter

#print axioms upper
end JSP233.IntervalWindow
