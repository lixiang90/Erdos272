module

public import Erdos272.Global.N20258.InitialPreparation20258

@[expose] public section
namespace JSP233.LowerRetainedStar
open StarCompletion StarResources30 CrossLine30 JointResources31 HarmonicAbel29 DenseDeletion40
open LowSteps32 APGeometry StarMidpoint67702 PrivatePairExistence
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- A single small avoider has a complement of half the ground. -/
private theorem half_lower {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (hN : 7≤N) (hc : c∈Ground N) (hF : Legal (Ground N) F)
    {T : Finset ℤ} (hT : T∈Avoiders F c) (half : 2*T.card≤N)
    (hkernel : (CommonKernel (Ground N) F c).card≤1)
    (hcounter : N.choose 2+1≤F.card) :
    (((N-1:ℕ):ℝ)^2/8)-(4:ℝ)*((N-1:ℕ):ℝ)-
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
  have hsize : N-1≤2*q+2 := by
    have := Finset.card_sdiff_add_card_inter V T
    have := Finset.card_le_card (Finset.inter_subset_right : V∩T⊆T)
    omega
  have hqR : ((N-1:ℕ):ℝ)≤2*(q:ℝ)+2 := by exact_mod_cast hsize
  have hnR : (6:ℝ)≤((N-1:ℕ):ℝ) := by exact_mod_cast (show 6≤N-1 by omega)
  have hfac : 0≤((q:ℝ)-(((N-1:ℕ):ℝ)-2)/2)*((q:ℝ)+(((N-1:ℕ):ℝ)-2)/2-1) := by
    apply mul_nonneg <;> linarith only [hqR,hnR]
  have hchoose : ((((N-1:ℕ):ℝ)-2)*(((N-1:ℕ):ℝ)-4)/8)≤(q.choose 2:ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith only [hfac]
  have hreqR : (q.choose 2:ℝ)+2*((N-1:ℕ):ℝ)+2≤2*((Avoiders F c).card:ℝ)+
      2*((CommonKernel (Ground N) F c).card:ℝ)+(APLarge (RootPart F c)).card+
        5*((N-1:ℕ):ℝ) := by exact_mod_cast hreq
  have hkR : ((CommonKernel (Ground N) F c).card:ℝ)≤1 := by exact_mod_cast hkernel
  nlinarith only [hchoose,hreqR,hkR,hnR]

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

/-- The ten smallest possible positive steps contain more than 8,100,000 members.
Some step therefore pays its full surplus, leaving at most nine small classes. -/
theorem small_kernel {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (lo : 18000 ≤ N) (hi : N < 2^16) (hc : c ∈ Ground N) (legal : Legal (Ground N) F)
    (two : 2 ≤ (Avoiders F c).card) (ker : (CommonKernel (Ground N) F c).card ≤ 1)
    (bad : ∀ S∈Avoiders F c, ¬IsAP S) (count : (Avoiders F c).card ≤ 8*N) : F.card ≤ B N := by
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
  have low := StarLower65172.actual_AP_lower (by omega : 7 ≤ N) hc legal two ker counter
  change n^2/18-7/2*n-2*(Avoiders F c).card+1 ≤ (A.card : ℝ) at low
  have tail := RootedArms20258.actual_ten hi hg ha hr hl hc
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
  have nlo : 17999 ≤ n := by dsimp only [n]; exact_mod_cast (show 17999 ≤ N-1 by omega)
  have sq := mul_nonneg (sub_nonneg.mpr nlo) np
  have bottom : 2*n^2/63-16*n-2*(Avoiders F c).card-1640 ≤ total := by
    linarith only [low,tail]
  obtain ⟨k,km,full,budget⟩ := actual_unpaid_steps_at 10 810000 (by decide) hc legal
  have big : 8100000 < total := by nlinarith only [bottom,q,sq,nlo]
  have kn : k ≤ 9 := by
    by_contra! hk
    have le := full (by omega)
    change total ≤ (10 : ℝ)*810000 at le
    linarith only [big,le]
  have knR : (k : ℝ) ≤ 9 := by exact_mod_cast kn
  change (F.card : ℝ)+(total-(k : ℝ)*810000)/21 ≤
    (Avoiders F c).card+(CommonKernel (Ground N) F c).card+((N-1).choose 2 : ℕ)+n/4 at budget
  by_cases existsSmall : ∃ S∈Avoiders F c, 2*S.card≤N
  · obtain ⟨S,hs,half⟩ := existsSmall
    have strong := half_lower (by omega : 7≤N) hc legal hs half ker counter
    change n^2/8-4*n-2*(Avoiders F c).card+1 ≤ (A.card : ℝ) at strong
    nlinarith only [strong,tail,q,kr,near,budget,knR,sq,nlo]
  · have few := few_large (by omega : 900≤N) hi legal bad existsSmall
    nlinarith only [bottom,few,eqn,kr,near,budget,knR,sq,nlo]

/-- If the entire retained family has a common point, the desired bound applies
to the original legal family, including all deleted members. -/
theorem actual_upper {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (lo : 18000 ≤ N) (hi : N < 2^16) (hc : c ∈ Ground N)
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
      · apply small_kernel lo hi hc legal two (by omega) bad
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
end JSP233.LowerRetainedStar

namespace JSP233.LowerStart
open StarCompletion APGeometry DenseDeletion40 HarmonicAbel29
open FamilyReflect43 OutsideEnvelope43 Reflect37 WitnessInterval43 CrossGap20258
open InitialPreparation109474 HarmonicLog55 RestrictedWitness44
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Both sides of the physical root partition the witness distances. -/
theorem smaller_cap {N : ℕ} {c : ℤ} (hn : 1 ≤ N) (hi : N < 2^15)
    (hc : c ∈ Ground N) : (WitnessException (Ground N) c : ℝ) ≤ 415*N := by
  have one : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have pow : (N : ℝ) ≤ (2 : ℝ)^15 := by exact_mod_cast hi.le
  have log := Real.log_le_log (by linarith only [one] : (0 : ℝ) < N) pow
  rw [Real.log_pow] at log
  have two : Real.log 2 ≤ 7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  have ell : Real.log N ≤ 21/2 := by norm_num at log; linarith only [log,two]
  have hh : Harmonic N ≤ 12 := (HarmonicSharp39.actual_harmonic_tight N 15 hi).trans (by norm_num)
  have hl := Real.log_nonneg one
  have poly : SimplexPolynomial (Real.log N) (Harmonic N) ≤ SimplexPolynomial (21/2) 12 := by
    dsimp only [SimplexPolynomial]
    gcongr
  have sc := mul_le_mul_of_nonneg_left poly (Nat.cast_nonneg (α := ℝ) N)
  norm_num [SimplexPolynomial] at sc
  have realBudget := TwoSidedMoment62.actual_simplex_exception_half hc
  dsimp only [SimplexPolynomial] at realBudget
  nlinarith only [sc,realBudget,one]

theorem actual_initial_preparation {N : ℕ} {F : Finset (Finset ℤ)}
    (hN : 18000≤N) (hhigh : N<2^15)
    (hF : Legal (Ground N) F) (hcard : B N≤F.card)
    (hcommon : ∃c∈Ground N,∀S∈Retained N 12 F,¬IsAP S→c∈S) :
    F.card≤B N ∨ ∃H : Finset (Finset ℤ),∃c L R : ℕ,∃P T : Finset ℤ,
      (H=F ∨ H=Family N F) ∧ H.card=F.card ∧ RootModel291012.Start N c L R H P T := by
  obtain ⟨c,hc,hroot⟩ := hcommon
  have hG := actual_retained_legal (r := 12) hF
  have hcase := CrossRootGap.actual_near_one_sided_reduction (e := 415) (by omega : 6 ≤ N)
    (smaller_cap (by omega) hhigh hc)
    ((HarmonicSharp39.actual_harmonic_tight N 15 hhigh).trans (by norm_num))
    (by exact_mod_cast (show 36*(415+18) ≤ N by omega))
    (by exact_mod_cast (show 144*(415+4) ≤ 5*N by omega)) hc hG hroot
    (actual_retained_above_cross_gap (by omega : 15853≤N) hF hcard)
  obtain ⟨H,hHF,hLH,hcardH,_hD,_hG,d,hd,hrootH,hcaseH⟩ :=
    actual_retained_right_orientation N 12 F c hF hc hroot hcase
  have hnearH : B N≤H.card := by omega
  rcases hcaseH with hstar | hright
  · have hb := LowerRetainedStar.actual_upper hN (by omega)
      hd hLH hstar
    exact Or.inl (by omega)
  · have htwo := actual_retained_card_two (by omega : 15853≤N) hLH hnearH
    obtain ⟨L,R,hLc,hLR,hRN,hP,hT,henv⟩ := actual_outside_member_envelope
      (actual_retained_legal hLH) htwo hright
    have hddata := (mem_ground N d).mp hd
    let c' := d.toNat
    have hcast : (c' : ℤ)=d := by dsimp only [c'];omega
    have hc' : (c' : ℤ)∈Ground N := by rwa [hcast]
    have hcL : c'<L := by omega
    have hroot' : ∀S∈Retained N 12 H,¬IsAP S→(c' : ℤ)∈S := by
      simpa only [hcast] using hrootH
    obtain ⟨P,hPG,hLP⟩ := hP
    obtain ⟨T,hTG,hTR⟩ := hT
    have hPF := (Finset.mem_filter.mp hPG).1
    have hcP : (c' : ℤ)∉P := by simpa only [hcast] using (Finset.mem_filter.mp hPG).2
    have hTF := (Finset.mem_filter.mp hTG).1
    have hcT : (c' : ℤ)∉T := by simpa only [hcast] using (Finset.mem_filter.mp hTG).2
    have houtside : ∀S∈Retained N 12 H,(c' : ℤ)∉S→
        (∃u∈S,u≤(L : ℤ)) ∧ ∃v∈S,(R : ℤ)≤v := by
      intro S hS hcS
      have hSG : S∈Avoiders (Retained N 12 H) d :=
        Finset.mem_filter.mpr ⟨hS,by simpa only [←hcast] using hcS⟩
      obtain ⟨⟨a,ha,haL,_haMin⟩,b,hb,hRb,_hbMax⟩ := henv S hSG
      exact ⟨⟨a,ha,haL⟩,b,hb,hRb⟩
    exact Or.inr ⟨H,c',L,R,P,T,hHF,hcardH,
      ⟨hc',hLH,hnearH,hcL,hLR,hRN,hroot',hPF,hcP,hLP,hTF,hcT,hTR,houtside⟩⟩


#print axioms actual_initial_preparation
end
end JSP233.LowerStart
