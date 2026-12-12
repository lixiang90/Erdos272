module

public import Erdos272.Retention.N4500.PrimitiveBasic
public import Erdos272.Retention.N4500.PrimitiveProfile
public import Erdos272.Retention.N4500.PrimitiveDensity
public import Erdos272.Counting.N4500.PrimitiveKernel

@[expose] public section
namespace JSP233.PrimitiveAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤4500*a*t ∧ 0≤4500*a*t^2-b*t-r ∧ d<4500*(4500*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 4500≤n) (hu : 0≤u)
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

theorem project {n l w r x y : ℝ} (lo : 4500≤n) (hl : 0≤l) (hw : 0≤w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2≤r*n+x*l+y*w+882)
    (a b : ℝ) (ok : Check r x y a b) : l<a*n ∧ w<b*n := by
  constructor
  · apply below lo hl _ ok.1
    nlinarith only [p,sq_nonneg (w-(329/200)*l-y)]
  · apply below lo hw _ ok.2
    nlinarith only [p,sq_nonneg ((114959/40000)*l-(329/200)*w-x),sq_nonneg w]

private theorem fewer {N : ℕ} {F A : Finset (Finset ℤ)} (lo : 4500≤N) (hi : N<2^16)
    (legal : Legal (Ground N) F) (sub : A⊆F) (bad : ∀ S∈A, ¬IsAP S)
    (large : ∀ S∈A, 41*N<100*S.card) : (A.card:ℝ)≤4*N := by
  have law : Legal (Ground N) A := ⟨fun S hs => legal.1 S (sub hs),
    fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
  have cap := IntrinsicTriples208.actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈A,((IntrinsicTriples208.Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have mass : (A.card:ℝ)*((N:ℝ)^2*4200/100000)≤(N.choose 3:ℝ) := by
    rw [show (A.card:ℝ)*((N:ℝ)^2*4200/100000)=∑ _S∈A,(N:ℝ)^2*4200/100000 by simp]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro S hs
    have big := (large S hs).le
    have nr : 41*(N:ℝ)≤100*S.card := by exact_mod_cast big
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤41*N) nr 2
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
  (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ 10*n+x*l-w+882+e ∨
  (w≤7*l/5+11 ∧ (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤
    (21/2)*n+(419/10)*l-w+882+e)

theorem sharpen {n l w e x : ℝ} (nlo : 4500≤n) (hl : 0≤l) (hw : 0≤w)
    (h : Strong n l w e x) (r a b : ℝ) (less : e≤r*n+w)
    (ok : Check (10+r) x 0 a b) (short : 7*a/5+11/4500≤b)
    (near : Test (9119/80000) (419/10+(49/200)*11) (21/2+r) 882 a) :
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

theorem final_price {L : ℕ} (pos : 1≤L) (small : L≤1085) :
    Harmonic L≤38/5 ∧ DyadicWidth20258.coefficient L-Harmonic L+38/5≤53/2+537/50 := by
  have pre : Harmonic 1023≤753/100 :=
    (HarmonicSharp39.actual_harmonic_tight 1023 10 (by decide)).trans (by norm_num)
  have harm : Harmonic L≤38/5 := by
    rcases le_total L 1023 with le|le
    · exact ((harmonic_mono le).trans pre).trans (by norm_num)
    have h := DoubleProfile.extension _ _ le
    have u : (L:ℝ)≤1085 := by exact_mod_cast small
    norm_num at h
    linarith only [h,u,pre]
  have one : (1:ℝ)≤L := by exact_mod_cast pos
  have log := Real.log_le_log (show (0:ℝ)<L by linarith only [one])
    (show (L:ℝ)≤2^10*(107/100) from (show (L:ℝ)≤1085 by exact_mod_cast small).trans (by norm_num))
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at log
  have two : Real.log 2≤347/500 := Real.log_two_lt_d9.le.trans (by norm_num)
  have tail := Real.log_le_sub_one_of_pos (show (0:ℝ)<107/100 by norm_num)
  have up : Real.log L≤701/100 := by norm_num at log; linarith only [log,two,tail]
  have sq := pow_le_pow_left₀ (Real.log_nonneg one) up 2
  refine ⟨harm,?_⟩
  unfold DyadicWidth20258.coefficient
  linarith only [up,sq,harm]

/-- The two successive coarse densities reduce the maximum step, then force intervals. -/
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 4500 ≤ N) (hi : N < 5000) (g : Start N c L R F P T) :
    PrimitiveProfile.Gates N c L R (Omitted N c F).card ∧
    Strong N L (Width N L R) (Omitted N c F).card (53/2) ∧ Width N L R≤366*(N:ℝ)/1000 ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 69*N < 100*S.card := by
  have nlo : (4500:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(327/50)*Width N L R+882 := by
    have raw := PrimitiveBasic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have c14 : coefficient L ≤ 57 := (coefficient_at pos (show L < 2^14 by omega)).trans (by norm_num)
  have om := PrimitiveAvoiders.actual_omitted (by omega : 4500≤N) (by omega : N<2^15)
    g.root_mem g.legal g.near_card g.root
  have raw := cost 57 8 c14 (by unfold Omitted; exact_mod_cast om)
  have first := project nlo (Nat.cast_nonneg _) hw raw (334/1000) (561/1000) (by norm_num [Check,Test])
  have size : 1000*L<334*N := by exact_mod_cast (show 1000*(L:ℝ)<334*N by linarith only [first.1])
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg _) hw (cost (207/5) 8 c11 (by unfold Omitted; exact_mod_cast om))
    (305/1000) (515/1000) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤515*N/1000 := by
    unfold Width at broad
    linarith only [broad.2]
  have large := PrimitiveDensity.initial lo (by omega) g (by linarith only [broad.1]) w
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s3 := PrimitiveDensity.step (m:=3) g (fun S hs h => by have := large S hs h; omega)
  have init : ((Omitted N c F).card:ℝ)≤8*N := by unfold Omitted; exact_mod_cast om
  have more := PrimitiveDensity.raise (t:=41) lo hi g small c11 (.inr (.inr ⟨rfl,rfl⟩)) s3 init
    PrimitiveSquare.three (by decide) (by norm_num)
  have less := fewer lo (by omega) g.legal sub bad
    (fun S hs => more S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := PrimitiveDensity.step (m:=2) g (fun S hs h => by have := more S hs h; omega)
  have half := PrimitiveDensity.raise (t:=51) lo hi g small c11 (.inr (.inl ⟨rfl,rfl⟩)) s2 less
    PrimitiveSquare.two (by decide) (by norm_num)
  have unit := SourceDensity.unit g (fun S hs h => by have := half S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have lr : L<R := by
    exact_mod_cast (show (L:ℝ)<R by linarith only [w,nlo])
  obtain ⟨gates,rooted⟩ := PrimitiveProfile.profile lo hi lr g unit small c11
  have derive (x h : ℝ) (up : HarmonicAbel29.Harmonic c≤h) (low : 29/4≤h)
      (price : coefficient L-HarmonicAbel29.Harmonic L+h≤x+537/50) :
      Strong N L (Width N L R) (Omitted N c F).card x := by
    by_cases edge : (2:ℝ)*L/5+11≤(N:ℝ)-R
    · exact .inl (rooted x h up low price edge)
    · refine .inr ⟨by unfold Width; linarith only [edge],?_⟩
      have sub := mul_le_mul_of_nonneg_right
        (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
        (sub_nonneg.mpr (by exact_mod_cast g.right_ground : (R:ℝ)≤N))
      dsimp only [PrimitiveProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
        Width] at gates ⊢
      nlinarith only [gates,sub,Nat.cast_nonneg (α:=ℝ) c]
  have strong := derive 31 (823/100)
    ((HarmonicSharp39.actual_harmonic_tight c 11 (by have := g.root_left; omega)).trans (by norm_num))
    (by norm_num) (by linarith only [DoubleProfile.local_price pos small])
  have density := PrimitiveDensity.raise (t:=62) lo hi g small c11 (.inl ⟨rfl,rfl⟩) s1 less
    PrimitiveSquare.one (by decide) (by norm_num)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have count := PrimitiveWindow.dense_crooked lo (by omega) law bad
    (fun S hs => density S (sub hs) (Finset.mem_filter.mp hs).2)
  have e : 6*((Omitted N c F).card:ℝ)≤5*N := by exact_mod_cast (show 6*(Omitted N c F).card≤5*N by omega)
  have sharp := sharpen nlo (Nat.cast_nonneg _) hw strong (21/25) (217/1000) (366/1000)
    (by linarith only [e,nlo,hw]) (by norm_num [Check,Test]) (by norm_num) (by norm_num [Test])
  have left : (L:ℝ)≤217*N/1000 := by linarith only [sharp.1]
  have span : Width N L R≤366*(N:ℝ)/1000 := by linarith only [sharp.2]
  have lc : 1000*L≤217*N := by exact_mod_cast (show 1000*(L:ℝ)≤217*N by linarith only [left])
  obtain ⟨hH,hc⟩ := final_price pos (by omega)
  have final := derive (53/2) (38/5) ((harmonic_mono g.root_left.le).trans hH) (by norm_num) hc
  have tight : ((Omitted N c F).card:ℝ)≤(21/25)*N := by linarith only [e,nlo]
  have endgame := PrimitiveDensity.raise (t:=69) lo hi g small c11 (.inl ⟨rfl,rfl⟩) s1 tight
    PrimitiveSquare.last (by decide) (by norm_num)
  exact ⟨gates,final,span,unit,endgame⟩

#print axioms actual
end
end JSP233.PrimitiveAxes
