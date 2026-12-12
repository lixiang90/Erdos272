module

public import Erdos272.Counting.N4000.IntervalPayment
public import Erdos272.Counting.N3400.CoverKernel
public import Erdos272.Retention.N3400.CoverAvoiders

@[expose] public section
namespace JSP233.CoverStar
open StarCompletion StarResources30 CrossLine30 JointResources31 HarmonicAbel29 DenseDeletion40
open LowSteps32 APGeometry StarMidpoint67702 PrivatePairExistence
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Count a larger complement when the omitting family is numerous. -/
private theorem complement_lower (t : ℕ) (casesT : t=38 ∨ t=42 ∨ t=50) {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (hN : 7≤N) (hc : c∈Ground N) (hF : Legal (Ground N) F)
    {T : Finset ℤ} (hT : T∈Avoiders F c) (half : 100*T.card+t*N≤100*N)
    (hkernel : (CommonKernel (Ground N) F c).card≤1)
    (hcounter : N.choose 2+1≤F.card) :
    (((N-1:ℕ):ℝ)^2*(t:ℝ)^2/20000)-(4:ℝ)*((N-1:ℕ):ℝ)-
      2*(Avoiders F c).card+1≤(APLarge (RootPart F c)).card := by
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
  have hsize : t*(N-1)≤100*q+100 := by
    have := Finset.card_sdiff_add_card_inter V T
    have := Finset.card_le_card (Finset.inter_subset_right : V∩T⊆T)
    rcases casesT with rfl|rfl|rfl <;> omega
  have hqR : (t:ℝ)*((N-1:ℕ):ℝ)≤100*(q:ℝ)+100 := by exact_mod_cast hsize
  have hnR : (6:ℝ)≤((N-1:ℕ):ℝ) := by exact_mod_cast (show 6≤N-1 by omega)
  let n : ℝ := ((N-1:ℕ):ℝ)
  have hfac : 0≤((q:ℝ)-((t:ℝ)*n-100)/100)*((q:ℝ)+((t:ℝ)*n-100)/100-1) := by
    dsimp only [n]; rcases casesT with rfl|rfl|rfl <;> norm_num at hqR ⊢ <;> apply mul_nonneg <;> linarith only [hqR,hnR]
  have hchoose : ((t:ℝ)*n-100)*((t:ℝ)*n-200)/20000≤(q.choose 2:ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith only [hfac]
  have hreqR : (q.choose 2:ℝ)+2*((N-1:ℕ):ℝ)+2≤2*((Avoiders F c).card:ℝ)+
      2*((CommonKernel (Ground N) F c).card:ℝ)+(APLarge (RootPart F c)).card+
        5*((N-1:ℕ):ℝ) := by exact_mod_cast hreq
  have hkR : ((CommonKernel (Ground N) F c).card:ℝ)≤1 := by exact_mod_cast hkernel
  dsimp only [n] at hchoose
  rcases casesT with rfl|rfl|rfl <;> norm_num at hchoose ⊢ <;> nlinarith only [hchoose,hreqR,hkR,hnR]

theorem small_kernel {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (lo : 3400 ≤ N) (hi : N < 2^13) (hc : c ∈ Ground N) (legal : Legal (Ground N) F)
    (ker : (CommonKernel (Ground N) F c).card ≤ 1)
    (bad : ∀ S∈Avoiders F c, ¬IsAP S) (count : (Avoiders F c).card ≤ 8*N) : F.card ≤ B N := by
  by_cases existsSmall : ∃ S∈Avoiders F c, 100*S.card≤62*N
  swap
  · apply StarBoundConcrete30.best_omitter_threshold_unconditional N F c hc legal bad
    have sub : Avoiders F c ⊆ F := Finset.filter_subset _ _
    have h := CoverWindow.dense_crooked (k:=(3*N+4)/5) lo (by omega) (by omega)
      ⟨fun S hs => legal.1 S (sub hs),fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩ (by omega) bad
      (fun S hs => by have := lt_of_not_ge (fun h => existsSmall ⟨S,hs,h⟩); omega)
    omega
  obtain ⟨S,hs,size⟩ := existsSmall
  by_contra failure
  have counter : N.choose 2+1 ≤ F.card := by unfold B at failure; omega
  let n : ℝ := ((N-1 : ℕ) : ℝ)
  let A := APLarge (RootPart F c)
  let total := ∑ d ∈ LowActive 10 c A, ((StepClass A (trueStep c) (d : ℤ)).card : ℝ)
  have hg : ∀ S ∈ A, S ⊆ Ground N := fun S hs =>
    legal.1 S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have ha : ∀ S ∈ A, IsAP S := fun _ hs => (Finset.mem_filter.mp hs).2.1
  have hr : Rooted A c := fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have hl : ∀ S ∈ A, 4 ≤ S.card := fun _ hs => (Finset.mem_filter.mp hs).2.2
  have tail := RootedArms20258.actual_ten (by omega) hg ha hr hl hc
  change (A.card : ℝ) ≤ total+n^2/42+(25/2)*n+1641 at tail
  have np : 0 ≤ n := Nat.cast_nonneg _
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
  have nlo : 3399 ≤ n := by dsimp only [n]; exact_mod_cast (show 3399 ≤ N-1 by omega)
  have sq := mul_nonneg (sub_nonneg.mpr nlo) np
  have budget := IntervalExtent.paid 10 hc legal
  change (F.card : ℝ)+(total-10*48000)/21 ≤
    (Avoiders F c).card+(CommonKernel (Ground N) F c).card+((N-1).choose 2 : ℕ)+n/4 at budget
  by_cases small : 50*(Avoiders F c).card≤47*N
  · have low := complement_lower 38 (.inl rfl) (by omega) hc legal hs (by omega) ker counter
    change n^2*(38:ℝ)^2/20000-4*n-2*(Avoiders F c).card+1 ≤ (A.card:ℝ) at low
    have few : 50*((Avoiders F c).card:ℝ)≤47*(n+1) := by rw [←eqn]; exact_mod_cast small
    nlinarith only [low,tail,few,kr,near,budget,sq,nlo]
  by_cases medium : (Avoiders F c).card≤3*N
  · have short : ∃ T∈Avoiders F c, 100*T.card≤58*N := by
      by_contra! wide
      have sub : Avoiders F c ⊆ F := Finset.filter_subset _ _
      have h := CoverWindow.dense_crooked (k:=(14*N+24)/25) lo (by omega) (by omega)
        ⟨fun S hs => legal.1 S (sub hs),fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩ (by omega) bad
        (fun S hs => by have := wide S hs; omega)
      omega
    obtain ⟨T,ht,s⟩ := short
    have low := complement_lower 42 (.inr (.inl rfl)) (by omega) hc legal ht (by omega) ker counter
    change n^2*(42:ℝ)^2/20000-4*n-2*(Avoiders F c).card+1 ≤ (A.card:ℝ) at low
    have few : ((Avoiders F c).card:ℝ)≤3*(n+1) := by rw [←eqn]; exact_mod_cast medium
    nlinarith only [low,tail,few,kr,near,budget,sq,nlo]
  -- Above 3N the intrinsic triples force an avoider of size at most N/2.
  have short : ∃T∈Avoiders F c, 100*T.card≤50*N := by
    by_contra! large
    have sub : Avoiders F c ⊆ F := Finset.filter_subset _ _
    have law : Legal (Ground N) (Avoiders F c) := ⟨fun S hs => legal.1 S (sub hs),
      fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
    have cap := IntrinsicTriples208.actual_capacity law
    rw [ground_card] at cap
    have bill : (∑ T∈Avoiders F c, ((IntrinsicTriples208.Pool T).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
    have mass : ((Avoiders F c).card:ℝ)*((N:ℝ)^2/18)≤(N.choose 3:ℝ) := by
      rw [show ((Avoiders F c).card:ℝ)*((N:ℝ)^2/18)=∑ _T∈Avoiders F c,(N:ℝ)^2/18 by simp]
      apply le_trans _ bill
      apply Finset.sum_le_sum
      intro T ht
      have big := (large T ht).le
      have sz : 50*(N:ℝ)≤100*T.card := by exact_mod_cast big
      have p := WeightAvoiders.pool (by omega : N≤2^18) (legal.1 T (sub ht)) (bad T ht) (by omega)
      nlinarith only [p,pow_le_pow_left₀ (show (0:ℝ)≤50*N by positivity) sz 2,sq_nonneg (T.card:ℝ)]
    rw [APResidual208.cast_choose_three] at mass
    have many : 3*(N:ℝ)≤(Avoiders F c).card := by exact_mod_cast (le_of_not_ge medium)
    have one : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    nlinarith only [mass,mul_le_mul_of_nonneg_right many (sq_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_right one (sq_nonneg (N:ℝ)),one]
  obtain ⟨T,ht,short⟩ := short
  have low := complement_lower 50 (.inr (.inr rfl)) (by omega) hc legal ht (by omega) ker counter
  change n^2*(50:ℝ)^2/20000-4*n-2*(Avoiders F c).card+1 ≤ (A.card:ℝ) at low
  nlinarith only [low,tail,q,kr,near,budget,sq,nlo]

/-- If the entire retained family has a common point, the desired bound applies
to the original legal family, including all deleted members. -/
theorem actual_upper {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (lo : 3400 ≤ N) (hi : N < 2^13) (hc : c ∈ Ground N)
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
          (CoverAvoiders.actual_eight (by omega : 3400 ≤ N) hi hc legal near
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
end JSP233.CoverStar
