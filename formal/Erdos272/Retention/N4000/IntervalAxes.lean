module

public import Erdos272.Retention.N4000.IntervalBasic
public import Erdos272.Retention.N4000.IntervalProfile
public import Erdos272.Retention.N4000.IntervalDensity
public import Erdos272.Counting.N4000.IntervalKernel

@[expose] public section
namespace JSP233.IntervalAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤4000*a*t ∧ 0≤4000*a*t^2-b*t-r ∧ d<4000*(4000*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 4000≤n) (hu : 0≤u)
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

theorem project {n l w r x y : ℝ} (lo : 4000≤n) (hl : 0≤l) (hw : 0≤w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2≤r*n+x*l+y*w+882)
    (a b : ℝ) (ok : Check r x y a b) : l<a*n ∧ w<b*n := by
  constructor
  · apply below lo hl _ ok.1
    nlinarith only [p,sq_nonneg (w-(329/200)*l-y)]
  · apply below lo hw _ ok.2
    nlinarith only [p,sq_nonneg ((114959/40000)*l-(329/200)*w-x),sq_nonneg w]

/-- The second alternative is narrow enough to control the mixed term directly. -/
def Strong (n l w e x : ℝ) : Prop :=
  (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ 10*n+x*l-w+882+e ∨
  (w≤7*l/5+11 ∧ (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤
    (21/2)*n+(419/10)*l-w+882+e)

theorem sharpen {n l w e x : ℝ} (nlo : 4000≤n) (hl : 0≤l) (hw : 0≤w)
    (h : Strong n l w e x) (r a b : ℝ) (less : e≤r*n+w)
    (ok : Check (10+r) x 0 a b) (short : 7*a/5+11/4000≤b)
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
open PrimitiveAxes (final_price)

/- The two successive coarse densities reduce the maximum step, then force intervals. -/
set_option maxHeartbeats 1400000 in
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 4000 ≤ N) (hi : N < 4500) (g : Start N c L R F P T) :
    IntervalProfile.Gates N c L R (Omitted N c F).card ∧
    1000*L≤226*N ∧ 1000*(L+(N-R))≤381*N ∧
    6*(Omitted N c F).card≤5*N ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 62*N < 100*S.card := by
  have nlo : (4000:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(61/10)*Width N L R+882 := by
    have raw := IntervalBasic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have c14 : coefficient L ≤ 57 := (coefficient_at pos (show L < 2^14 by omega)).trans (by norm_num)
  have om := IntervalAvoiders.actual_omitted (by omega : 4000≤N) (by omega : N<2^15)
    g.root_mem g.legal g.near_card g.root
  have raw := cost 57 8 c14 (by unfold Omitted; exact_mod_cast om)
  have first := project nlo (Nat.cast_nonneg _) hw raw (360/1000) (610/1000) (by norm_num [Check,Test])
  have size : 1000*L<360*N := by exact_mod_cast (show 1000*(L:ℝ)<360*N by linarith only [first.1])
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg _) hw (cost (207/5) 8 c11 (by unfold Omitted; exact_mod_cast om))
    (328/1000) (554/1000) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤554*N/1000 := by
    unfold Width at broad
    linarith only [broad.2]
  have large := IntervalDensity.initial lo (by omega) g (by linarith only [broad.1]) w
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s4 := IntervalDensity.step (m:=4) g (fun S hs h => by have := large S hs h; omega)
  have init : ((Omitted N c F).card:ℝ)≤8*N := by unfold Omitted; exact_mod_cast om
  have fourth := IntervalDensity.raise (t:=336) lo (by omega) g small c11
    (.inr (.inr (.inr ⟨rfl,rfl⟩))) s4 (by
      norm_num [IntervalExterior.extra,Width]
      linarith only [w,nlo,init]) IntervalSquare.four (by decide) (by norm_num)
  have s3 := IntervalDensity.step (m:=3) g (fun S hs h => by have := fourth S hs h; omega)
  have more := IntervalDensity.raise (t:=370) lo (by omega) g small c11
    (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [IntervalExterior.extra] using init)
    IntervalSquare.three (by decide) (by norm_num)
  have less := IntervalDensity.fewer (v:=5) (t:=370) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => more S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := IntervalDensity.step (m:=2) g (fun S hs h => by have := more S hs h; omega)
  have firstHalf := IntervalDensity.raise (t:=475) lo (by omega) g small c11
    (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [IntervalExterior.extra] using less)
    IntervalSquare.two (by decide) (by norm_num)
  have three := IntervalDensity.fewer (v:=3) (t:=475) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => firstHalf S (sub hs) (Finset.mem_filter.mp hs).2)
  have half := IntervalDensity.raise (t:=501) lo (by omega) g small c11
    (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [IntervalExterior.extra] using three)
    IntervalSquare.twoAgain (by decide) (by norm_num)
  have unit := SourceDensity.unit g (fun S hs h => by have := half S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have lr : L<R := by
    exact_mod_cast (show (L:ℝ)<R by linarith only [w,nlo])
  obtain ⟨gates,rooted⟩ := IntervalProfile.profile lo (by omega) lr g unit small c11
  have derive (x h : ℝ) (up : HarmonicAbel29.Harmonic c≤h) (low : 29/4≤h)
      (price : coefficient L-HarmonicAbel29.Harmonic L+h≤x+537/50) :
      Strong N L (Width N L R) (Omitted N c F).card x := by
    by_cases edge : (2:ℝ)*L/5+11≤(N:ℝ)-R
    · exact .inl (rooted x h up low price edge)
    · refine .inr ⟨by unfold Width; linarith only [edge],?_⟩
      have sub := mul_le_mul_of_nonneg_right
        (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
        (sub_nonneg.mpr (by exact_mod_cast g.right_ground : (R:ℝ)≤N))
      dsimp only [IntervalProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
        Width] at gates ⊢
      nlinarith only [gates,sub,Nat.cast_nonneg (α:=ℝ) c]
  have strong := derive 31 (823/100)
    ((HarmonicSharp39.actual_harmonic_tight c 11 (by have := g.root_left; omega)).trans (by norm_num))
    (by norm_num) (by linarith only [DoubleProfile.local_price pos small])
  have density := IntervalDensity.raise (t:=620) lo (by omega) g small c11 (.inl ⟨rfl,rfl⟩) s1
    (by simpa [IntervalExterior.extra] using three)
    IntervalSquare.one (by decide) (by norm_num)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have count := IntervalWindow.dense_crooked lo (by omega) law bad
    (fun S hs => by have := density S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have e : 6*((Omitted N c F).card:ℝ)≤5*N := by exact_mod_cast (show 6*(Omitted N c F).card≤5*N by omega)
  have low : ((Omitted N c F).card:ℝ)≤(21/25)*N+Width N L R := by linarith only [e,nlo,hw]
  have sharp := sharpen nlo (Nat.cast_nonneg _) hw strong (21/25) (234/1000) (395/1000)
    low (by norm_num [Check,Test]) (by norm_num) (by norm_num [Test])
  have lc : 1000*L≤234*N := by exact_mod_cast (show 1000*(L:ℝ)≤234*N by linarith only [sharp.1])
  obtain ⟨hH,hc⟩ := final_price pos (by omega)
  have final := derive (53/2) (38/5) ((harmonic_mono g.root_left.le).trans hH) (by norm_num) hc
  have endgame := sharpen nlo (Nat.cast_nonneg _) hw final (21/25) (226/1000) (381/1000)
    low (by norm_num [Check,Test]) (by norm_num) (by norm_num [Test])
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  rw [width] at endgame
  refine ⟨gates,?_,?_,by omega,unit,fun S hs h => by have := density S hs h; omega⟩
  · exact_mod_cast (show 1000*(L:ℝ)≤226*N by linarith only [endgame.1])
  · exact_mod_cast (show 1000*((L+(N-R):ℕ):ℝ)≤381*N by linarith only [endgame.2])

#print axioms actual
end
end JSP233.IntervalAxes
