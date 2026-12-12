module

public import Erdos272.Retention.N6000.SlideBasic
public import Erdos272.Retention.N6000.SlideProfile
public import Erdos272.Retention.N6000.SlideDensity
public import Erdos272.Counting.N6000.SlideKernel

@[expose] public section
namespace JSP233.SlideAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤6000*a*t ∧ 0≤6000*a*t^2-b*t-r ∧ d<6000*(6000*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 6000≤n) (hu : 0≤u)
    (p : a*u^2≤b*u+r*n+d) (ok : Test a b r d t) : u<t*n := by
  obtain ⟨ha,ht,slope,pos,limit⟩ := ok
  have hn : 0≤n := by linarith only [lo]
  have rate : 0≤a*(u+t*n)-b := by
    nlinarith only [slope,mul_nonneg ha hu,mul_le_mul_of_nonneg_right lo (mul_nonneg ha ht)]
  by_contra! h
  have q := mul_nonneg (sub_nonneg.mpr h) rate
  have v := mul_nonneg (sub_nonneg.mpr lo) (mul_nonneg (mul_nonneg ha (sq_nonneg t)) hn)
  nlinarith only [q,v,mul_nonneg (sub_nonneg.mpr lo) pos,limit,p]

def Check (r x y a b : ℝ) : Prop :=
  Test (3359/40000) (x+(329/200)*y) r (882+y^2/2) a ∧
  Test (2921/100000) (y+(329/200)*x/(114959/40000)) r (882+x^2/(114959/20000)) b

theorem project {n l w r x y : ℝ} (lo : 6000≤n) (hl : 0≤l) (hw : 0≤w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2≤r*n+x*l+y*w+882)
    (a b : ℝ) (ok : Check r x y a b) : l<a*n ∧ w<b*n := by
  constructor
  · apply below lo hl _ ok.1
    nlinarith only [p,sq_nonneg (w-(329/200)*l-y)]
  · apply below lo hw _ ok.2
    nlinarith only [p,sq_nonneg ((114959/40000)*l-(329/200)*w-x),sq_nonneg w]

private theorem few {N : ℕ} {F A : Finset (Finset ℤ)} (lo : 6000≤N) (hi : N<2^16)
    (legal : Legal (Ground N) F) (sub : A⊆F) (bad : ∀ S∈A, ¬IsAP S)
    (large : ∀ S∈A, 189*N<500*S.card) : (A.card:ℝ)≤(23/5)*N := by
  have law : Legal (Ground N) A := ⟨fun S hs => legal.1 S (sub hs),
    fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
  have cap := IntrinsicTriples208.actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈A,((IntrinsicTriples208.Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have mass : (A.card:ℝ)*((N:ℝ)^2*363/10000)≤(N.choose 3:ℝ) := by
    rw [show (A.card:ℝ)*((N:ℝ)^2*363/10000)=∑ _S∈A,(N:ℝ)^2*363/10000 by simp]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro S hs
    have big := (large S hs).le
    have nr : 189*(N:ℝ)≤500*S.card := by exact_mod_cast big
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤189*N) nr 2
    apply le_trans _ (WeightAvoiders.pool (by omega : N≤2^18)
      (legal.1 S (sub hs)) (bad S hs) (by omega))
    nlinarith only [sq]
  have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  rw [APResidual208.cast_choose_three] at mass
  have cube := mul_le_mul_of_nonneg_right pos (sq_nonneg (N:ℝ))
  apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2 by positivity)
  change (A.card:ℝ)*_≤_
  nlinarith only [mass,cube,pos]

private theorem fewer {N : ℕ} {F A : Finset (Finset ℤ)} (lo : 6000≤N) (hi : N<2^16)
    (legal : Legal (Ground N) F) (sub : A⊆F) (bad : ∀ S∈A, ¬IsAP S)
    (large : ∀ S∈A, 46*N<100*S.card) : (A.card:ℝ)≤(31/10)*N := by
  have law : Legal (Ground N) A := ⟨fun S hs => legal.1 S (sub hs),
    fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
  have cap := IntrinsicTriples208.actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈A,((IntrinsicTriples208.Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have mass : (A.card:ℝ)*((N:ℝ)^2*5377/100000)≤(N.choose 3:ℝ) := by
    rw [show (A.card:ℝ)*((N:ℝ)^2*5377/100000)=∑ _S∈A,(N:ℝ)^2*5377/100000 by simp]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro S hs
    have big := (large S hs).le
    have nr : 46*(N:ℝ)≤100*S.card := by exact_mod_cast big
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤46*N) nr 2
    apply le_trans _ (WeightAvoiders.pool (by omega : N≤2^18)
      (legal.1 S (sub hs)) (bad S hs) (by omega))
    nlinarith only [sq]
  have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  rw [APResidual208.cast_choose_three] at mass
  have cube := mul_le_mul_of_nonneg_right pos (sq_nonneg (N:ℝ))
  apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2 by positivity)
  change (A.card:ℝ)*_≤_
  nlinarith only [mass,cube,pos]

/-- The second alternative is narrow enough to control the mixed term directly. -/
def Strong (n l w e x : ℝ) : Prop :=
  (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ (21/2)*n+x*l-w+882+e ∨
  (w≤7*l/5+11 ∧ (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤
    (54/5)*n+(419/10)*l+(327/50)*w+882+e)

theorem sharpen {n l w e x : ℝ} (nlo : 6000≤n) (hl : 0≤l) (hw : 0≤w)
    (h : Strong n l w e x) (r a b : ℝ) (less : e≤r*n+w)
    (ok : Check (21/2+r) x 0 a b) (short : 7*a/5+11/6000≤b)
    (near : Test (9119/80000) (419/10+(377/50)*(7/5)+(49/200)*11) (54/5+r) (882+(377/50)*11) a) :
    l≤a*n ∧ w≤b*n := by
  rcases h with h|⟨span,p⟩
  · have ax := project nlo hl hw (by linarith only [h,less]) a b ok
    exact ⟨ax.1.le,ax.2.le⟩
  · have small : l<a*n := by
      apply below nlo hl _ near
      nlinarith only [sq_nonneg (w-7*l/5),mul_le_mul_of_nonneg_left span hl,span,p,less]
    have tight := mul_le_mul_of_nonneg_right short (show 0≤n by linarith only [nlo])
    exact ⟨small.le,by linarith only [nlo,small,tight,span]⟩

open HarmonicAbel29

theorem final_price {L : ℕ} (pos : 1≤L) (small : L≤1210) :
    Harmonic L≤196/25 ∧ DyadicWidth20258.coefficient L-Harmonic L+196/25≤27+281/25 := by
  have pre : Harmonic 1023≤753/100 :=
    (HarmonicSharp39.actual_harmonic_tight 1023 10 (by decide)).trans (by norm_num)
  have harm : Harmonic L≤196/25 := by
    rcases le_total L 1023 with le|le
    · exact ((harmonic_mono le).trans pre).trans (by norm_num)
    have h := DoubleProfile.extension _ _ le
    have u : (L:ℝ)≤1210 := by exact_mod_cast small
    norm_num at h
    linarith only [h,u,pre]
  have one : (1:ℝ)≤L := by exact_mod_cast pos
  have log := Real.log_le_log (show (0:ℝ)<L by linarith only [one])
    (show (L:ℝ)≤2^10*(119/100) from (show (L:ℝ)≤1210 by exact_mod_cast small).trans (by norm_num))
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at log
  have two : Real.log 2≤347/500 := Real.log_two_lt_d9.le.trans (by norm_num)
  have tail := Real.log_le_sub_one_of_pos (show (0:ℝ)<119/100 by norm_num)
  have up : Real.log L≤143/20 := by norm_num at log; linarith only [log,two,tail]
  have sq := pow_le_pow_left₀ (Real.log_nonneg one) up 2
  refine ⟨harm,?_⟩
  unfold DyadicWidth20258.coefficient
  linarith only [up,sq,harm]

/-- The two successive coarse densities reduce the maximum step, then force intervals. -/
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 6000 ≤ N) (hi : N < 6500) (g : Start N c L R F P T) :
    SlideProfile.Gates N c L R (Omitted N c F).card ∧
    Strong N L (Width N L R) (Omitted N c F).card 27 ∧ Width N L R≤311*(N:ℝ)/1000 ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 656*N < 1000*S.card := by
  have nlo : (6000:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(327/50)*Width N L R+882 := by
    have raw := SlideBasic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have c14 : coefficient L ≤ 57 := (coefficient_at pos (show L < 2^14 by omega)).trans (by norm_num)
  have om := SlideAvoiders.actual_omitted (by omega : 6000≤N) (by omega : N<2^16)
    g.root_mem g.legal g.near_card g.root
  have raw := cost 57 8 c14 (by unfold Omitted; exact_mod_cast om)
  have first := project nlo (Nat.cast_nonneg _) hw raw (280/1000) (470/1000) (by norm_num [Check,Test])
  have size : 1000*L<280*N := by exact_mod_cast (show 1000*(L:ℝ)<280*N by linarith only [first.1])
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg _) hw (cost (207/5) 8 c11 (by unfold Omitted; exact_mod_cast om))
    (254/1000) (428/1000) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤428*N/1000 := by
    unfold Width at broad
    linarith only [broad.2]
  have large := SlideDensity.initial lo (by omega) g (by linarith only [broad.1]) w
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have less := few lo (by omega) g.legal sub bad
    (fun S hs => (large S (sub hs) (Finset.mem_filter.mp hs).2).1)
  have mid := project nlo (Nat.cast_nonneg _) hw (cost (207/5) (23/5) c11 less)
    (236/1000) (399/1000) (by norm_num [Check,Test])
  have more (S) (hs : S∈F) (miss : (c:ℤ)∉S) := (large S hs miss).2
    (by linarith only [mid.1]) (by unfold Width at mid; linarith only [mid.2])
  have leftOver := fewer lo (by omega) g.legal sub bad
    (fun S hs => more S (sub hs) (Finset.mem_filter.mp hs).2)
  have last := project nlo (Nat.cast_nonneg _) hw (cost (207/5) (31/10) c11 leftOver)
    (230/1000) (386/1000) (by norm_num [Check,Test])
  have tight (far : 13*(N:ℝ)≤100*c) : (L:ℝ)≤218*N/1000 ∧ (L:ℝ)+((N:ℝ)-R)≤368*N/1000 := by
    have saving := SlideBasic.profile lo (by omega) g _ c11
    have p := project (r:=1212/100) (x:=419/10) (y:=327/50) nlo (Nat.cast_nonneg (α:=ℝ) L) hw
      (by linarith only [saving,leftOver,far]) (218/1000) (368/1000) (by norm_num [Check,Test])
    unfold Width at p
    exact ⟨by linarith only [p.1],by linarith only [p.2]⟩
  have unit := SourceDensity.unit g (SlideDensity.half lo (by omega) g
    (by unfold Width at last; linarith only [last.2]) tight more)
  have lr : L<R := by
    unfold Width at last
    exact_mod_cast (show (L:ℝ)<R by linarith only [last.2,nlo])
  obtain ⟨gates,rooted⟩ := SlideProfile.profile lo hi lr g unit small c11
  have derive (x h : ℝ) (up : HarmonicAbel29.Harmonic c≤h) (low : 31/4≤h)
      (price : coefficient L-HarmonicAbel29.Harmonic L+h≤x+281/25) :
      Strong N L (Width N L R) (Omitted N c F).card x := by
    by_cases edge : (2:ℝ)*L/5+11≤(N:ℝ)-R
    · exact .inl (rooted x h up low price edge)
    · refine .inr ⟨by unfold Width; linarith only [edge],?_⟩
      have p := SlideBasic.profile lo (by omega) g _ c11
      linarith only [p,Nat.cast_nonneg (α:=ℝ) c]
  have strong := derive (753/25) (823/100)
    ((HarmonicSharp39.actual_harmonic_tight c 11 (by have := g.root_left; omega)).trans (by norm_num))
    (by norm_num) (by linarith only [DoubleProfile.local_price pos small])
  have density := SlideDensity.actual_density lo (by omega) g gates (by linarith only [last.1]) leftOver unit
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have count := SlideWindow.dense_crooked lo (by omega) law bad
    (fun S hs => (density S (sub hs) (Finset.mem_filter.mp hs).2).1)
  have e : 6*((Omitted N c F).card:ℝ)≤5*N := by exact_mod_cast (show 6*(Omitted N c F).card≤5*N by omega)
  have sharp := sharpen nlo (Nat.cast_nonneg _) hw strong (21/25) (185/1000) (311/1000)
    (by linarith only [e,nlo,hw]) (by norm_num [Check,Test]) (by norm_num) (by norm_num [Test])
  have left : (L:ℝ)≤185*N/1000 := by linarith only [sharp.1]
  have span : Width N L R≤311*(N:ℝ)/1000 := by linarith only [sharp.2]
  have lc : 1000*L≤185*N := by exact_mod_cast (show 1000*(L:ℝ)≤185*N by linarith only [left])
  obtain ⟨hH,hc⟩ := final_price pos (by omega)
  have final := derive 27 (196/25)
    ((harmonic_mono g.root_left.le).trans hH) (by norm_num) hc
  exact ⟨gates,final,span,unit,fun S hs miss => (density S hs miss).2 left e⟩

#print axioms actual
end
end JSP233.SlideAxes
