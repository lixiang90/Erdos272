module

public import Erdos272.Counting.N12000.PowerKernel

@[expose] public section
namespace JSP233.PowerRetainedStar
open StarCompletion StarResources30 CrossLine30 JointResources31 HarmonicAbel29 DenseDeletion40
open LowSteps32 APGeometry StarMidpoint67702 PrivatePairExistence
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- If all avoiders are large and crooked their private triples already
bound their number by 3N, independently of the star budget. -/
private theorem few_large {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} (lo : 900≤N) (hi : N<2^16)
    (legal : Legal (Ground N) F) (bad : ∀ S∈Avoiders F c, ¬IsAP S)
    (large : ¬∃ S∈Avoiders F c, 2*S.card≤N) : ((Avoiders F c).card:ℝ)≤3*N := by
  let A := Avoiders F c
  have sub : A⊆F := Finset.filter_subset _ _
  have law : Legal (Ground N) A := ⟨fun S hs => legal.1 S (sub hs),
    fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
  have cap := IntrinsicTriples208.actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈A,((IntrinsicTriples208.Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have mass : (A.card:ℝ)*((N:ℝ)^2/16)≤(N.choose 3:ℝ) := by
    rw [show (A.card:ℝ)*((N:ℝ)^2/16)=∑ _S∈A,(N:ℝ)^2/16 by simp]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro S hs
    have big : N≤2*S.card := le_of_not_ge fun h => large ⟨S,hs,h⟩
    have nr : (N:ℝ)≤2*S.card := by exact_mod_cast big
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N) nr 2
    apply le_trans _ (RootAvoiderCount20258.pool_quarter (by omega : N≤2^18)
      (legal.1 S (sub hs)) (bad S hs) (by omega))
    nlinarith only [sq]
  have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  rw [APResidual208.cast_choose_three] at mass
  have cube := mul_le_mul_of_nonneg_right pos (sq_nonneg (N:ℝ))
  apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2 by positivity)
  change (A.card:ℝ)*_≤_
  nlinarith only [mass,cube,pos]

/-- Above 3N avoiders, the private triple count forces a half-sized
avoider. The additional complement pairs cover the excess at rate 21. -/
private theorem complement_lower {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (hN : 12000≤N) (hc : c∈Ground N) (hF : Legal (Ground N) F)
    {T : Finset ℤ} (hT : T∈Avoiders F c) (half : 100*T.card≤61*N)
    (extra : (Avoiders F c).card≤3*N ∨ 2*T.card≤N) (count : (Avoiders F c).card≤8*N)
    (hkernel : (CommonKernel (Ground N) F c).card≤1)
    (hcounter : N.choose 2+1≤F.card) :
    (((N-1:ℕ):ℝ)^2*1521/20000)-(4:ℝ)*((N-1:ℕ):ℝ)-
      2*(Avoiders F c).card+1+21*max (((Avoiders F c).card:ℝ)-3*N) 0≤(APLarge (RootPart F c)).card := by
  let V := (Ground N).erase c
  let q := (V\T).card
  have hV : V.card=N-1 := by dsimp [V]; rw [Finset.card_erase_of_mem hc,ground_card]
  have ht := transversal_complement_count V (Avoiders F c) T hT
  rw [hV] at ht
  have hsupply : (APActiveSteps c (APLarge (RootPart F c))).card+
      (SingletonPrivateLarge c (Ground N) (RootPart F c)).card≤5*(N-1) := by
    have ha := BudgetLoss31.actual_active_card_le N F c hF
    have hq := SingletonCapacity32.actual_ground_singleton_card_le hc hF
    have hdiv : (N-1)/4≤N-1 := Nat.div_le_self (N-1) 4
    omega
  have hj := actual_joint_budget_of_defect_supply c (Ground N) F hc hF (5*(N-1)) hsupply
  rw [ground_card] at hj
  have hM := StarBudget30.small_budget_identity N (by omega : 1≤N)
  have hreq : q.choose 2+2*(N-1)+2≤2*(Avoiders F c).card+
      2*(CommonKernel (Ground N) F c).card+(APLarge (RootPart F c)).card+5*(N-1) := by
    dsimp only [q,V] at *
    omega
  have hsize : 39*(N-1)≤100*q+100 := by
    have := Finset.card_sdiff_add_card_inter V T
    have := Finset.card_le_card (Finset.inter_subset_right : V∩T⊆T)
    omega
  have hqR : 39*((N-1:ℕ):ℝ)≤100*(q:ℝ)+100 := by exact_mod_cast hsize
  have hnR : (6:ℝ)≤((N-1:ℕ):ℝ) := by exact_mod_cast (show 6≤N-1 by omega)
  let n : ℝ := ((N-1:ℕ):ℝ)
  have hfac : 0≤((q:ℝ)-(39*n-100)/100)*((q:ℝ)+(39*n-100)/100-1) := by
    dsimp only [n]; apply mul_nonneg <;> linarith only [hqR,hnR]
  have hchoose : (39*n-100)*(39*n-200)/20000≤(q.choose 2:ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith only [hfac]
  have hreqR : (q.choose 2:ℝ)+2*((N-1:ℕ):ℝ)+2≤2*((Avoiders F c).card:ℝ)+
      2*((CommonKernel (Ground N) F c).card:ℝ)+(APLarge (RootPart F c)).card+
        5*((N-1:ℕ):ℝ) := by exact_mod_cast hreq
  have hkR : ((CommonKernel (Ground N) F c).card:ℝ)≤1 := by exact_mod_cast hkernel
  rcases extra with few|tiny
  · have le : ((Avoiders F c).card:ℝ)≤3*N := by exact_mod_cast few
    rw [max_eq_right (sub_nonpos.mpr le)]
    dsimp only [n] at hchoose
    nlinarith only [hchoose,hreqR,hkR,hnR]
  · have le : ((Avoiders F c).card:ℝ)≤8*N := by exact_mod_cast count
    have ln : 11999≤n := by dsimp [n]; exact_mod_cast (show 11999≤N-1 by omega)
    have ne : (N:ℝ)=n+1 := by dsimp only [n]; exact_mod_cast (show N=N-1+1 by omega)
    have bonus : max (((Avoiders F c).card:ℝ)-3*N) 0≤5*(n+1) := by
      apply max_le <;> linarith only [le,ne,ln]
    have wide : n≤2*(q:ℝ)+2 := by
      have := Finset.card_sdiff_add_card_inter V T
      have := Finset.card_le_card (Finset.inter_subset_right : V∩T⊆T)
      dsimp only [n]
      exact_mod_cast (show N-1≤2*q+2 by omega)
    have sq : 0≤((q:ℝ)-n/2+1)*((q:ℝ)+n/2-2) := by
      apply mul_nonneg <;> linarith only [wide,ln]
    rw [Nat.cast_choose_two] at hreqR
    have nn := mul_le_mul_of_nonneg_right ln (show 0≤n by linarith only [ln])
    dsimp only [n] at *
    nlinarith only [bonus,sq,nn,ln,hreqR,hkR]

theorem small_kernel {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (lo : 12000 ≤ N) (hi : N < 2^16) (hc : c ∈ Ground N) (legal : Legal (Ground N) F)
    (ker : (CommonKernel (Ground N) F c).card ≤ 1)
    (bad : ∀ S∈Avoiders F c, ¬IsAP S) (count : (Avoiders F c).card ≤ 8*N) : F.card ≤ B N := by
  by_cases existsSmall : ∃ S∈Avoiders F c, 100*S.card≤61*N
  swap
  · apply StarBoundConcrete30.best_omitter_threshold_unconditional N F c hc legal bad
    have sub : Avoiders F c ⊆ F := Finset.filter_subset _ _
    exact (PowerWindow.dense_crooked (by omega : 10000≤N) (by omega)
      ⟨fun S hs => legal.1 S (sub hs),fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩ bad
      (fun S hs => lt_of_not_ge (fun h => existsSmall ⟨S,hs,h⟩))).trans (le_max_right _ _)
  have pick : ∃ S∈Avoiders F c, 100*S.card≤61*N ∧ ((Avoiders F c).card≤3*N ∨ 2*S.card≤N) := by
    by_cases half : ∃ S∈Avoiders F c, 2*S.card≤N
    · obtain ⟨S,hs,small⟩ := half
      exact ⟨S,hs,by omega,.inr small⟩
    obtain ⟨S,hs,small⟩ := existsSmall
    exact ⟨S,hs,small,.inl (by exact_mod_cast few_large (by omega) hi legal bad half)⟩
  obtain ⟨S,hs,size,extra⟩ := pick
  by_contra failure
  have counter : N.choose 2+1 ≤ F.card := by unfold B at failure; omega
  let n : ℝ := ((N-1 : ℕ) : ℝ)
  let A := APLarge (RootPart F c)
  let total := ∑ d ∈ LowActive 6 c A, ((StepClass A (trueStep c) (d : ℤ)).card : ℝ)
  have hg : ∀ S ∈ A, S ⊆ Ground N := fun S hs =>
    legal.1 S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have ha : ∀ S ∈ A, IsAP S := fun _ hs => (Finset.mem_filter.mp hs).2.1
  have hr : Rooted A c := fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have hl : ∀ S ∈ A, 4 ≤ S.card := fun _ hs => (Finset.mem_filter.mp hs).2.2
  have low := complement_lower lo hc legal hs size extra count ker counter
  let bonus := max (((Avoiders F c).card:ℝ)-3*N) 0
  have paid : ((Avoiders F c).card:ℝ)-3*N ≤ bonus := le_max_left _ _
  have free : 0≤bonus := le_max_right _ _
  change n^2*1521/20000-4*n-2*(Avoiders F c).card+1+21*bonus ≤ (A.card : ℝ) at low
  have tail := actual_AP_total 6 N c A hg ha hr hl hc
  have np : 0 ≤ n := Nat.cast_nonneg _
  have harm : Harmonic (N-1)≤12 :=
    (HarmonicSharp39.actual_harmonic_tight (N-1) 16 (by omega)).trans (by norm_num)
  have scaled := mul_le_mul_of_nonneg_left harm np
  norm_num only [Nat.cast_ofNat] at tail
  change (A.card:ℝ) ≤ total+n^2/26+2*n*Harmonic (N-1)+n at tail
  have eqn : (N : ℝ) = n+1 := by
    dsimp only [n]
    exact_mod_cast (show N = N-1+1 by omega)
  have q : ((Avoiders F c).card : ℝ) ≤ 8*(n+1) := by
    rw [←eqn]
    exact_mod_cast count
  have kr : ((CommonKernel (Ground N) F c).card : ℝ) ≤ 1 := by exact_mod_cast ker
  have near : ((N-1).choose 2 : ℝ)+n+1 ≤ F.card := by
    have hid := StarBudget30.small_budget_identity N (by omega : 1 ≤ N)
    have hidR : (N.choose 2 : ℝ)+1 = (N : ℝ)+((N-1).choose 2 : ℝ) := by exact_mod_cast hid.symm
    have cr : (N.choose 2 : ℝ)+1 ≤ F.card := by exact_mod_cast counter
    linarith only [eqn,cr,hidR]
  have nlo : 11999 ≤ n := by dsimp only [n]; exact_mod_cast (show 11999 ≤ N-1 by omega)
  have sq := mul_nonneg (sub_nonneg.mpr nlo) np
  have bottom : (1521/20000-1/26)*n^2-29*n-2*(Avoiders F c).card+1+21*bonus ≤ total := by
    linarith only [low,tail,scaled]
  obtain ⟨k,km,full,budget⟩ := actual_unpaid_steps_at 6 810000 (by decide) hc legal
  have big : 4860000 < total := by nlinarith only [bottom,q,sq,nlo,free]
  have kn : k ≤ 5 := by
    by_contra! hk
    have le := full (by omega)
    change total ≤ (6 : ℝ)*810000 at le
    linarith only [big,le]
  have knR : (k : ℝ) ≤ 5 := by exact_mod_cast kn
  change (F.card : ℝ)+(total-(k : ℝ)*810000)/21 ≤
    (Avoiders F c).card+(CommonKernel (Ground N) F c).card+((N-1).choose 2 : ℕ)+n/4 at budget
  nlinarith only [bottom,q,kr,near,budget,knR,sq,nlo,paid,eqn]

/-- If the entire retained family has a common point, the desired bound applies
to the original legal family, including all deleted members. -/
theorem actual_upper {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (lo : 12000 ≤ N) (hi : N < 2^16) (hc : c ∈ Ground N)
    (legal : Legal (Ground N) F) (root : Rooted (Retained N 12 F) c) : F.card ≤ B N := by
  by_cases near : B N ≤ F.card
  · have sub : Avoiders F c ⊆ Deleted N 12 F := by
      intro S hs
      obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hs
      by_contra nd
      exact miss (root S (Finset.mem_sdiff.mpr ⟨mem,nd⟩))
    have bad : ∀ S ∈ Avoiders F c, ¬ IsAP S := fun _ hs => (Finset.mem_filter.mp (sub hs)).2.1
    by_cases two : 2 ≤ (Avoiders F c).card
    · by_cases large : 2 ≤ (CommonKernel (Ground N) F c).card
      · have paid := AnchorCompletion38.actual_crooked_large_kernel_payment N F c hc legal two large bad
        omega
      · apply small_kernel lo hi hc legal (by omega) bad
        apply (Finset.card_le_card ?_).trans
          (RootAvoiderCount20258.actual_eight (by omega : 9000 ≤ N) hi hc legal near
            (fun S hs _ => root S hs))
        intro S hs
        obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem,bad S hs⟩,miss⟩
    · apply StarBoundConcrete30.best_omitter_threshold_unconditional N F c hc legal bad
      exact (show (Avoiders F c).card ≤ 5*N/6 by omega).trans (le_max_right _ _)
  · omega

#print axioms small_kernel
#print axioms actual_upper
end
end JSP233.PowerRetainedStar
