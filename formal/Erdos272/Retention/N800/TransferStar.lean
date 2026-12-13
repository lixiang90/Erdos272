module

public import Erdos272.Counting.N850.ChainBudget
public import Erdos272.Counting.N800.TransferKernel
public import Erdos272.Arithmetic.N1310.Dual1310Harmonic
public import Erdos272.Retention.N800.TransferAvoiders

@[expose] public section
namespace JSP233.TransferStar
open StarCompletion StarResources30 CrossLine30 JointResources31 HarmonicAbel29 DenseDeletion40
open SourceBridge208 LowSteps32 APGeometry StarMidpoint67702 PrivatePairExistence
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- A short avoider forces many large progressions through the root. -/
private theorem complement_lower (t : ℕ) (casesT : t=34 ∨ t=52 ∨ t=40 ∨ t=37) {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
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
    rcases casesT with rfl|rfl|rfl|rfl <;> omega
  have hqR : (t:ℝ)*((N-1:ℕ):ℝ)≤100*(q:ℝ)+100 := by exact_mod_cast hsize
  have hnR : (6:ℝ)≤((N-1:ℕ):ℝ) := by exact_mod_cast (show 6≤N-1 by omega)
  let n : ℝ := ((N-1:ℕ):ℝ)
  have hfac : 0≤((q:ℝ)-((t:ℝ)*n-100)/100)*((q:ℝ)+((t:ℝ)*n-100)/100-1) := by
    dsimp only [n]; rcases casesT with rfl|rfl|rfl|rfl <;> norm_num at hqR ⊢ <;> apply mul_nonneg <;> linarith only [hqR,hnR]
  have hchoose : ((t:ℝ)*n-100)*((t:ℝ)*n-200)/20000≤(q.choose 2:ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith only [hfac]
  have hreqR : (q.choose 2:ℝ)+2*((N-1:ℕ):ℝ)+2≤2*((Avoiders F c).card:ℝ)+
      2*((CommonKernel (Ground N) F c).card:ℝ)+(APLarge (RootPart F c)).card+
        5*((N-1:ℕ):ℝ) := by exact_mod_cast hreq
  have hkR : ((CommonKernel (Ground N) F c).card:ℝ)≤1 := by exact_mod_cast hkernel
  dsimp only [n] at hchoose
  rcases casesT with rfl|rfl|rfl|rfl <;> norm_num at hchoose ⊢ <;> nlinarith only [hchoose,hreqR,hkR,hnR]

set_option maxHeartbeats 1400000 in
theorem small_kernel {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (lo : 800 ≤ N) (hi : N < 850) (hc : c ∈ Ground N) (legal : Legal (Ground N) F)
    (ker : (CommonKernel (Ground N) F c).card ≤ 1)
    (bad : ∀ S∈Avoiders F c, ¬IsAP S) (count : (Avoiders F c).card ≤ 775*N/100) : F.card ≤ B N := by
  by_cases existsSmall : ∃ S∈Avoiders F c, 100*S.card≤66*N
  swap
  · apply StarBoundConcrete30.best_omitter_threshold_unconditional N F c hc legal bad
    have sub : Avoiders F c ⊆ F := Finset.filter_subset _ _
    have h := TransferWindow.dense_crooked (k:=(5*N+7)/8) lo (by omega) (by omega)
      ⟨fun S hs => legal.1 S (sub hs),fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩ (by omega) bad
      (fun S hs => by have := lt_of_not_ge (fun h => existsSmall ⟨S,hs,h⟩); omega)
    omega
  obtain ⟨S,hs,size⟩ := existsSmall
  by_contra failure
  have counter : N.choose 2+1 ≤ F.card := by unfold B at failure; omega
  let n : ℝ := ((N-1 : ℕ) : ℝ)
  let A := APLarge (RootPart F c)
  let total := ∑ d ∈ LowActive 16 c A, ((StepClass A (trueStep c) (d : ℤ)).card : ℝ)
  have hg : ∀ S ∈ A, S ⊆ Ground N := fun S hs =>
    legal.1 S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have ha : ∀ S ∈ A, IsAP S := fun _ hs => (Finset.mem_filter.mp hs).2.1
  have hr : Rooted A c := fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have hl : ∀ S ∈ A, 4 ≤ S.card := fun _ hs => (Finset.mem_filter.mp hs).2.2
  have tail := StarMidpoint67702.actual_AP_total 16 N c A hg ha hr hl hc
  norm_num only [Nat.cast_ofNat] at tail
  change (A.card : ℝ) ≤ total+n^2/66+2*n*Harmonic (N-1)+n at tail
  have np : 0 ≤ n := Nat.cast_nonneg _
  have eqn : (N : ℝ) = n+1 := by
    dsimp only [n]
    exact_mod_cast (show N = N-1+1 by omega)
  have q : ((Avoiders F c).card : ℝ) ≤ (775/100)*(n+1) := by
    rw [←eqn]
    have hc : 100*((Avoiders F c).card:ℝ)≤775*N := by
      exact_mod_cast (show 100*(Avoiders F c).card≤775*N by omega)
    linarith only [hc]
  have kr : ((CommonKernel (Ground N) F c).card : ℝ) ≤ 1 := by exact_mod_cast ker
  have near : ((N-1).choose 2 : ℝ)+n+1+n/4 ≤ F.card := by
    have unit : 4*(N.choose 2:ℝ)+N+4≤4*F.card := by
      exact_mod_cast (show 4*N.choose 2+N+4≤4*F.card by unfold B at failure; omega)
    rw [Nat.cast_choose_two] at unit ⊢
    rw [eqn] at unit
    change n*(n-1)/2+n+1+n/4≤_
    linarith only [unit]
  have nlo : 799 ≤ n := by dsimp only [n]; exact_mod_cast (show 799 ≤ N-1 by omega)
  have sq := mul_nonneg (sub_nonneg.mpr nlo) np
  have hh := Dual1310Harmonic.bound 848 7330 (show N-1≤848 by omega) (by decide +kernel)
  have harm := mul_le_mul_of_nonneg_left hh
    (show 0≤2*n by linarith only [np])
  have charge (t v : ℝ) (ok : FrontierHeight.Fits t 0 0 v) : (F.card:ℝ)+t*total≤(Avoiders F c).card+(CommonKernel (Ground N) F c).card+
      ((N-1).choose 2:ℕ)+n/4+16*v := by
    have pos := (mem_ground N c).mp hc
    have key : (c.toNat:ℤ)=c := by omega
    have b := ChainBudget.actual_budget ok (by omega : N≤720896) (show (c.toNat:ℤ)∈Ground N by rwa [key]) legal
    simp only [key] at b
    exact b
  by_cases small : ∃ T ∈ Avoiders F c, 100*T.card≤48*N
  · obtain ⟨T,ht,small⟩ := small
    have budget := charge (167/1000) 162 (by norm_num [FrontierHeight.Fits])
    have low := complement_lower 52 (.inr (.inl rfl)) (by omega) hc legal ht (by omega) ker counter
    change n^2*(52:ℝ)^2/20000-4*n-2*(Avoiders F c).card+1 ≤ (A.card:ℝ) at low
    nlinarith only [low,tail,harm,q,kr,near,budget,sq,nlo]
  have few := TransferAvoiders.fewer (v:=256/100) (t:=480) (by decide) (by norm_num) lo (by omega)
    legal (show Avoiders F c⊆F from Finset.filter_subset _ _) bad
    (fun T ht => by have := lt_of_not_ge (fun h => small ⟨T,ht,h⟩); omega)
  by_cases moderate : ∃ T ∈ Avoiders F c, 100*T.card≤60*N
  · obtain ⟨T,ht,moderate⟩ := moderate
    have budget := charge (142/1000) 106 (by norm_num [FrontierHeight.Fits])
    have low := complement_lower 40 (.inr (.inr (.inl rfl))) (by omega) hc legal ht (by omega) ker counter
    change n^2*(40:ℝ)^2/20000-4*n-2*(Avoiders F c).card+1 ≤ (A.card:ℝ) at low
    nlinarith only [low,tail,harm,few,eqn,kr,near,budget,sq,nlo]
  have few := TransferAvoiders.fewer (v:=164/100) (t:=600) (by decide) (by norm_num) lo (by omega)
    legal (show Avoiders F c⊆F from Finset.filter_subset _ _) bad
    (fun T ht => by have := lt_of_not_ge (fun h => moderate ⟨T,ht,h⟩); omega)
  by_cases medium : ∃ T ∈ Avoiders F c, 100*T.card≤63*N
  · obtain ⟨T,ht,medium⟩ := medium
    have budget := charge (123/1000) 84 (by norm_num [FrontierHeight.Fits])
    have low := complement_lower 37 (.inr (.inr (.inr rfl))) (by omega) hc legal ht (by omega) ker counter
    change n^2*(37:ℝ)^2/20000-4*n-2*(Avoiders F c).card+1 ≤ (A.card:ℝ) at low
    nlinarith only [low,tail,harm,few,eqn,kr,near,budget,sq,nlo]
  have sub : Avoiders F c ⊆ F := Finset.filter_subset _ _
  have bound := TransferWindow.dense_crooked (k:=(599*N+999)/1000) lo (by omega) (by omega)
    ⟨fun S hs => legal.1 S (sub hs),fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩ (by omega) bad
    (fun T ht => by have := lt_of_not_ge (fun h => medium ⟨T,ht,h⟩); omega)
  have few : 100*((Avoiders F c).card:ℝ)≤89*N := by
    exact_mod_cast (show 100*(Avoiders F c).card≤89*N by omega)
  have budget := charge (103/1000) 69 (by norm_num [FrontierHeight.Fits])
  have low := complement_lower 34 (.inl rfl) (by omega) hc legal hs (by omega) ker counter
  change n^2*(34:ℝ)^2/20000-4*n-2*(Avoiders F c).card+1 ≤ (A.card:ℝ) at low
  nlinarith only [low,tail,harm,few,eqn,kr,near,budget,sq,nlo]

/-- If the entire retained family has a common point, the desired bound applies
to the original legal family, including all deleted members. -/
theorem actual_upper {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (lo : 800 ≤ N) (hi : N < 850) (hc : c ∈ Ground N)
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
        have bound := TransferAvoiders.actual_scaled lo hi hc legal near (fun S hs _ => root S hs)
        apply (Finset.card_le_card ?_).trans
          (show ((CrookedMembers F).filter (fun S => c ∉ S)).card ≤ 775*N/100 by omega)
        intro S hs
        obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem,bad S hs⟩,miss⟩
    · apply StarBoundConcrete30.best_omitter_threshold_unconditional N F c hc legal bad
      exact (show (Avoiders F c).card ≤ 5*N/6 by omega).trans (le_max_right _ _)
  · omega

#print axioms small_kernel
#print axioms actual_upper
end
end JSP233.TransferStar
