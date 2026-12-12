module

public import Erdos272.Retention.N7000.TripleBasic
public import Erdos272.Retention.N7000.TripleProfile
public import Erdos272.Retention.N7000.TripleDensity
public import Erdos272.Counting.N7000.TripleKernel

@[expose] public section
namespace JSP233.TripleAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤7000*a*t ∧ 0≤7000*a*t^2-b*t-r ∧ d<7000*(7000*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 7000≤n) (hu : 0≤u)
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

theorem project {n l w r x y : ℝ} (lo : 7000≤n) (hl : 0≤l) (hw : 0≤w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2≤r*n+x*l+y*w+882)
    (a b : ℝ) (ok : Check r x y a b) : l<a*n ∧ w<b*n := by
  constructor
  · apply below lo hl _ ok.1
    nlinarith only [p,sq_nonneg (w-(329/200)*l-y)]
  · apply below lo hw _ ok.2
    nlinarith only [p,sq_nonneg ((114959/40000)*l-(329/200)*w-x),sq_nonneg w]

private theorem few {N : ℕ} {F A : Finset (Finset ℤ)} (lo : 7000≤N) (hi : N<2^16)
    (legal : Legal (Ground N) F) (sub : A⊆F) (bad : ∀ S∈A, ¬IsAP S)
    (large : ∀ S∈A, 43*N<100*S.card) : (A.card:ℝ)≤(18/5)*N := by
  have law : Legal (Ground N) A := ⟨fun S hs => legal.1 S (sub hs),
    fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
  have cap := IntrinsicTriples208.actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈A,((IntrinsicTriples208.Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have mass : (A.card:ℝ)*((N:ℝ)^2*469/10000)≤(N.choose 3:ℝ) := by
    rw [show (A.card:ℝ)*((N:ℝ)^2*469/10000)=∑ _S∈A,(N:ℝ)^2*469/10000 by simp]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro S hs
    have big := (large S hs).le
    have nr : 43*(N:ℝ)≤100*S.card := by exact_mod_cast big
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤43*N) nr 2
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

theorem sharpen {n l w e x : ℝ} (nlo : 7000≤n) (hl : 0≤l) (hw : 0≤w)
    (h : Strong n l w e x) (r a b : ℝ) (less : e≤r*n+w)
    (ok : Check (21/2+r) x 0 a b) (short : 7*a/5+11/7000≤b)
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

/-- Obtain a first triple count at density 43/100, force unit steps, then
use the common central interval at density 61/100 for the last projection. -/
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 7000 ≤ N) (hi : N < 7500) (g : Start N c L R F P T) :
    TripleProfile.Gates N c L R (Omitted N c F).card ∧
    Strong N L (Width N L R) (Omitted N c F).card (547/20) ∧ Width N L R≤283*(N:ℝ)/1000 ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 642*N < 1000*S.card := by
  have nlo : (7000:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(327/50)*Width N L R+882 := by
    have raw := TripleBasic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have c14 : coefficient L ≤ 57 := (coefficient_at pos (show L < 2^14 by omega)).trans (by norm_num)
  have om := TripleAvoiders.actual_omitted (by omega : 7000≤N) (by omega : N<2^16)
    g.root_mem g.legal g.near_card g.root
  have raw := cost 57 8 c14 (by unfold Omitted; exact_mod_cast om)
  have first := project nlo (Nat.cast_nonneg _) hw raw (247/1000) (417/1000) (by norm_num [Check,Test])
  have size : 1000*L<247*N := by exact_mod_cast (show 1000*(L:ℝ)<247*N by linarith only [first.1])
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg _) hw (cost (207/5) 8 c11 (by unfold Omitted; exact_mod_cast om))
    (230/1000) (389/1000) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤389*N/1000 := by
    unfold Width at broad
    linarith only [broad.2]
  have large := TripleDensity.initial lo (by omega) g (by linarith only [broad.1]) w
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have less := few lo (by omega) g.legal sub bad
    (fun S hs => (large S (sub hs) (Finset.mem_filter.mp hs).2).1)
  have last := project nlo (Nat.cast_nonneg _) hw (cost (207/5) (18/5) c11 less)
    (209/1000) (353/1000) (by norm_num [Check,Test])
  have unit := SourceDensity.unit g (fun S hs miss => (large S hs miss).2
    (by linarith only [last.1]) (by unfold Width at last; linarith only [last.2]))
  have lr : L<R := by
    unfold Width at last
    exact_mod_cast (show (L:ℝ)<R by linarith only [last.2,nlo])
  obtain ⟨gates,rooted⟩ := TripleProfile.profile lo hi lr g unit small c11
  have derive (x h : ℝ) (up : HarmonicAbel29.Harmonic c≤h) (low : 31/4≤h)
      (price : coefficient L-HarmonicAbel29.Harmonic L+h≤x+281/25) :
      Strong N L (Width N L R) (Omitted N c F).card x := by
    by_cases edge : (2:ℝ)*L/5+11≤(N:ℝ)-R
    · exact .inl (rooted x h up low price edge)
    · refine .inr ⟨by unfold Width; linarith only [edge],?_⟩
      have p := TripleBasic.profile lo (by omega) g _ c11
      linarith only [p,Nat.cast_nonneg (α:=ℝ) c]
  have strong := derive (753/25) (823/100)
    ((HarmonicSharp39.actual_harmonic_tight c 11 (by have := g.root_left; omega)).trans (by norm_num))
    (by norm_num) (by linarith only [DoubleProfile.local_price pos small])
  have narrow := sharpen nlo (Nat.cast_nonneg _) hw strong (18/5) (184/1000) (310/1000)
    (by linarith only [less,hw]) (by norm_num [Check,Test]) (by norm_num) (by norm_num [Test])
  have density := TripleDensity.actual_density lo (by omega) g (by linarith only [narrow.1])
    (by unfold Width at narrow; linarith only [narrow.2]) unit
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have count := TripleWindow.dense_crooked lo (by omega) law bad
    (fun S hs => (density S (sub hs) (Finset.mem_filter.mp hs).2).1)
  have e : 6*((Omitted N c F).card:ℝ)≤5*N := by exact_mod_cast (show 6*(Omitted N c F).card≤5*N by omega)
  have sharp := sharpen nlo (Nat.cast_nonneg _) hw strong (21/25) (168/1000) (283/1000)
    (by linarith only [e,nlo,hw]) (by norm_num [Check,Test]) (by norm_num) (by norm_num [Test])
  have left : (L:ℝ)≤168*N/1000 := by linarith only [sharp.1]
  have span : Width N L R≤283*(N:ℝ)/1000 := by linarith only [sharp.2]
  have cap : 1000*L≤168*N := by exact_mod_cast (show 1000*(L:ℝ)≤168*N by linarith only [left])
  obtain ⟨hH,hc⟩ := WeightProfile.final_price pos (by omega)
  have strong' := derive (547/20) (196/25)
    ((HarmonicAbel29.harmonic_mono g.root_left.le).trans hH) (by norm_num) hc
  exact ⟨gates,strong',span,unit,fun S hs miss => (density S hs miss).2 left span⟩

theorem absolute {n l w e : ℝ} (hi : n≤7499) (hl : 0≤l) (h : Strong n l w e (547/20)) (paid : e≤w) :
    l<1151 := by
  by_contra! big
  rcases h with main|⟨span,p⟩
  · nlinarith only [main,paid,hi,big,sq_nonneg (l-1151),sq_nonneg (w-(329/200)*l)]
  · nlinarith only [sq_nonneg (w-7*l/5),mul_le_mul_of_nonneg_left span hl,
      span,p,paid,hi,big,sq_nonneg (l-1151)]

#print axioms actual
end
end JSP233.TripleAxes
