module

public import Erdos272.Global.N20258.PopulationRanges20258

@[expose] public section
namespace JSP233.AffineWindow
open StarCompletion PrivatePairExistence APClasses88404 IntrinsicTriples208 PaddedSource20258
open FirstSparseCut20258 SparseSmall39 Density41 ResidueCapacity20258 ConcentratedCut20258
open PopulationRanges20258 PopulationBands20258
open scoped Classical BigOperators
set_option autoImplicit false

/-- Subtracting an affine charge leaves the chord error of the cubic unchanged. -/
theorem chord {a n b x k s : ℝ} (lo : a≤n) (hi : n≤b)
    (bend : 387679*x≤138655*(a+n+b)+99000)
    (left : k+s*(a-1)≤PriceChord20258.allowance a x)
    (right : k+s*(b-1)≤PriceChord20258.allowance b x) :
    k+s*(n-1)≤PriceChord20258.allowance n x := by
  by_cases same : a=b
  · have eqn : n=a := by linarith only [lo,hi,same]
    simpa only [eqn] using left
  have width : 0<b-a := by linarith only [lt_of_le_of_ne (lo.trans hi) same]
  have ends := add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left right (sub_nonneg.mpr lo))
  have curve := mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (sub_nonneg.mpr bend)
  apply le_of_mul_le_mul_left (a := b-a) _ width
  unfold PriceChord20258.allowance PriceChord20258.target VariablePrice20258.bound at *
  nlinarith only [ends,mul_nonneg width.le curve]

def rootRate (z : Block) (s h : ℕ) : ℕ :=
  if s≤z.length+1 then 0 else h-UniformNumeric84364.value (z.length+1)

def slope (z : Block) (U s h : ℕ) : ℕ :=
  rootRate z s h*z.upperCut+(z.price-h)*U

def fixed (z : Block) (fee : ℕ) := (1+tail z)*z.price+fee

/-- Clear the common denominator once, before checking any numerical endpoint. -/
def scaled (n x k : ℕ) : Prop :=
  1000000*k+1964000*n*x+120406*x^3+138655*n^3+99000*n^2+630000*n+1000000 ≤ 387679*n^2*x

def fits (z : Block) (U s h fee t : ℕ) : Prop :=
  scaled (t-1) z.price (fixed z fee+slope z U s h*(t-2))

def Valid (z : Block) (L U s h fee : ℕ) : Prop :=
  161≤z.lo ∧ z.lo≤z.hi ∧ z.hi<2^16 ∧ 2≤z.lowerCut ∧
  (z.length=1 ∨ 5000*((z.upperCut-1)*z.length+17)≤443*z.lo ∨ (z.upperCut-1)*z.length+1≤L) ∧
  s≤max z.lowerCut (z.length+1) ∧ 4≤z.length+1 ∧ z.length+1≤549 ∧
  0<z.price ∧ h≤z.price ∧ z.hi-1≤2*z.price ∧
  387679*z.price≤138655*(3*(z.lo-1))+99000 ∧ fits z U s h fee z.lo ∧ fits z U s h fee z.hi

instance (z : Block) (L U s h v : ℕ) : Decidable (Valid z L U s h v) := by
  unfold Valid fits scaled
  infer_instance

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
theorem upper {N m s h v L U : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ} {z : Block}
    (lo : z.lo≤N) (hi : N≤z.hi) (lc : z.lowerCut≤m) (uc : m≤z.upperCut)
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (valid : Valid z L U s h v)
    (many : L*(N-2)<(CrookedMembers F).card) (few : (CrookedMembers F).card≤U*(N-2))
    (source : ∀ A : Finset (Finset ℤ), A⊆CrookedMembers F → (∀ S∈A,s≤S.card) →
      h*A.card≤(∑ S∈A,(Pool S).card)+v) : F.card≤B N := by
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
  have tall {S : Finset ℤ} (hs : S∈H) : z.length+1≤S.card := by
    have ne : S.Nonempty := by
      by_cases eq : S=T
      · subst S; exact Finset.card_pos.mp (by rw [cut.size]; omega)
      · exact (isAP_nonempty (legal.2 S (hsub hs) T (actual_sparse_membership.mp cut.omitter).1 eq)).mono Finset.inter_subset_left
    apply long (hsub hs)
    by_contra! bad
    have pos := Finset.card_pos.mpr ne
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show S.card=1 by omega)
    exact (Finset.mem_filter.mp hs).2 (hp ▸ singleton_isAP p)
  have pay : h*H.card ≤ (∑ S∈H,(Pool S).card)+v+rootRate z s h*(z.upperCut*(N-2)) := by
    by_cases allLarge : s≤z.length+1
    · simpa [rootRate,allLarge] using source H (Finset.Subset.refl _) (fun _ hS => allLarge.trans (tall hS))
    let R := RootPart H c
    let A := H.filter (fun S => c∉S)
    let r := min h (UniformNumeric84364.value (z.length+1))
    have ha := source A (Finset.filter_subset _ _) (by
      intro S hs
      obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hs
      obtain ⟨inside,bad⟩ := Finset.mem_filter.mp mem
      have sc : m≤S.card := by
        by_cases sp : 12*S.card≤N
        · exact cut.minimum S (actual_sparse_membership.mpr ⟨inside,bad,sp⟩) miss
        · omega
      have := tall mem
      omega)
    have hr : r*R.card≤∑ S∈R,(Pool S).card := by
      have each (S : Finset ℤ) (hs : S∈R) : r≤(Pool S).card := by
        have mem : S∈H := (Finset.mem_filter.mp hs).1
        exact UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S (hsub mem))
          (Finset.mem_filter.mp mem).2 four top (tall mem) (min_le_right ..)
      simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_comm r] using Finset.sum_le_sum each
    have degree := MixedOmitter20258.actual_degree legal (actual_sparse_membership.mp cut.omitter).1 cut.misses
    rw [cut.size] at degree
    have standard := degreeBudget_closed N m (by omega) (by omega)
    have rcard : R.card≤z.upperCut*(N-2) := degree.trans
      (((Nat.le_add_right _ _).trans standard.le).trans (Nat.mul_le_mul_right _ uc))
    have parts : R.card+A.card=H.card := Finset.card_filter_add_card_filter_not (s:=H) _
    have mass : (∑ S∈R,(Pool S).card)+(∑ S∈A,(Pool S).card)=∑ S∈H,(Pool S).card :=
      Finset.sum_filter_add_sum_filter_not H (fun S => c∈S) (fun S => (Pool S).card)
    have price : r+rootRate z s h=h := by dsimp [r,rootRate]; rw [ite_eq_right allLarge]; omega
    have rootSplit := congrArg (fun t : ℕ => t*R.card) price
    change (r+rootRate z s h)*R.card=h*R.card at rootSplit
    rw [Nat.add_mul] at rootSplit
    have algebra : h*H.card=r*R.card+h*A.card+rootRate z s h*R.card := by
      rw [←parts,Nat.mul_add]
      omega
    have debt := Nat.mul_le_mul_left (rootRate z s h) rcard
    omega
  have massF := Finset.sum_le_sum_of_subset_of_nonneg hsub (f:=fun S => (Pool S).card)
    (fun _ _ _ => Nat.zero_le _)
  have expense : z.price*H.card≤(∑ S∈F,(Pool S).card)+v+slope z U s h*(N-2) := by
    have mix : z.price*H.card=h*H.card+(z.price-h)*H.card := by rw [←Nat.add_mul,Nat.add_sub_of_le covered]
    rw [mix]
    calc
      _ ≤ ((∑ S∈H,(Pool S).card)+v+rootRate z s h*(z.upperCut*(N-2)))+(z.price-h)*(U*(N-2)) :=
        Nat.add_le_add pay (Nat.mul_le_mul_left _ few)
      _ ≤ ((∑ S∈F,(Pool S).card)+v+rootRate z s h*(z.upperCut*(N-2)))+(z.price-h)*(U*(N-2)) := by omega
      _ = _ := by unfold slope; ring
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
  have joint := VariablePrice20258.actual (by omega : 62≤N) pos
    (show ((N-1:ℕ):ℝ)≤2*x by dsimp only [x]; exact_mod_cast (show N-1≤2*z.price by omega)) legal
  have mid := chord (n:=((N-1:ℕ):ℝ)) (by exact_mod_cast Nat.sub_le_sub_right lo 1)
    (by exact_mod_cast Nat.sub_le_sub_right hi 1) (by
      exact_mod_cast (show 387679*z.price≤138655*((z.lo-1)+(N-1)+(z.hi-1))+99000 by omega))
    (castFit (by omega) left) (castFit (by omega) right)
  rw [←shift (by omega : 2≤N)] at mid
  have target := mul_le_mul_of_nonneg_right (PriceChord20258.target_le (show 1≤N by omega)) pos.le
  have bill : x*(H.card:ℝ)≤(∑ S∈F,((Pool S).card:ℝ))+v+(slope z U s h:ℝ)*((N-2:ℕ):ℝ) := by
    dsimp only [x]; exact_mod_cast expense
  have scaled := mul_le_mul_of_nonneg_right apR pos.le
  have eqn := congrArg (fun t : ℝ => t*x) split
  unfold PriceChord20258.allowance fixed at mid
  push_cast at mid
  have final : (F.card:ℝ)*x≤(B N:ℝ)*x := by
    dsimp only [x] at *
    nlinarith only [mid,joint,bill,scaled,eqn,target]
  exact (not_lt_of_ge (by exact_mod_cast le_of_mul_le_mul_right final pos : F.card≤B N)) counter

end JSP233.AffineWindow
