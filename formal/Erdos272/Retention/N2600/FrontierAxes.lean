module

public import Erdos272.Retention.N2600.FrontierBasic
public import Erdos272.Retention.N2600.FrontierProfile
public import Erdos272.Retention.N2600.FrontierDensity
public import Erdos272.Counting.N2600.FrontierKernel

@[expose] public section
namespace JSP233.FrontierAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤2600*a*t ∧ 0≤2600*a*t^2-b*t-r ∧ d<2600*(2600*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 2600≤n) (hu : 0≤u)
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

theorem project {n l w r x y : ℝ} (lo : 2600≤n) (hl : 0≤l) (hw : 0≤w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2≤r*n+x*l+y*w+882)
    (a b : ℝ) (ok : Check r x y a b) : l<a*n ∧ w<b*n := by
  constructor
  · apply below lo hl _ ok.1
    nlinarith only [p,sq_nonneg (w-(329/200)*l-y)]
  · apply below lo hw _ ok.2
    nlinarith only [p,sq_nonneg ((114959/40000)*l-(329/200)*w-x),sq_nonneg w]

open HarmonicAbel29
open PrimitiveAxes (final_price)

private theorem price {L : ℕ} (pos : 1≤L) (lim : L≤1464) : coefficient L≤199/5 := by
  have pre : Harmonic 1023≤753/100 :=
    (HarmonicSharp39.actual_harmonic_tight 1023 10 (by decide)).trans (by norm_num)
  have harm : Harmonic L≤8 := by
    rcases le_total L 1023 with le|le
    · exact ((harmonic_mono le).trans pre).trans (by norm_num)
    have h := DoubleProfile.extension _ _ le
    have u : (L:ℝ)≤1464 := by exact_mod_cast lim
    norm_num at h
    linarith only [h,u,pre]
  have one : (1:ℝ)≤L := by exact_mod_cast pos
  have log := Real.log_le_log (show (0:ℝ)<L by linarith only [one])
    (show (L:ℝ)≤2^10*(143/100) from (show (L:ℝ)≤1464 by exact_mod_cast lim).trans (by norm_num))
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at log
  have two : Real.log 2≤347/500 := Real.log_two_lt_d9.le.trans (by norm_num)
  have tail := Real.log_le_sub_one_of_pos (show (0:ℝ)<143/100 by norm_num)
  have up : Real.log L≤74/10 := by norm_num at log; linarith only [log,two,tail]
  have sq := pow_le_pow_left₀ (Real.log_nonneg one) up 2
  unfold coefficient
  linarith only [up,sq,harm]

private theorem small_price {L : ℕ} (pos : 1≤L) (lim : L≤778) :
    Harmonic L≤184/25 ∧ coefficient L-Harmonic L+184/25≤126/5+511/50 := by
  have base := HarmonicSharp39.actual_harmonic_tight 511 9 (by decide)
  have t := RootHeight20258.harmonic_tangent L 512 (by decide)
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at t base
  have cap : (L:ℝ)≤778 := by exact_mod_cast lim
  have harm : Harmonic L≤184/25 := by linarith only [base,t,cap]
  have one : (1:ℝ)≤L := by exact_mod_cast pos
  have log := Real.log_le_log (show (0:ℝ)<L by linarith only [one])
    (show (L:ℝ)≤2^9*(247/200)^2 from cap.trans (by norm_num))
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at log
  have two : Real.log 2≤347/500 := Real.log_two_lt_d9.le.trans (by norm_num)
  have tail := Real.log_le_sub_one_of_pos (show (0:ℝ)<247/200 by norm_num)
  have up : Real.log L≤168/25 := by norm_num at log; linarith only [log,two,tail]
  have sq := pow_le_pow_left₀ (Real.log_nonneg one) up 2
  refine ⟨harm,?_⟩
  unfold coefficient
  linarith only [up,sq,harm]

/-- The Hall bound needs one oblique projection, so the two
coordinate maxima need never be added. -/
private theorem inclined {n l w x t a : ℝ} (lo : a≤n)
    (q : (114959/80000)*l^2-(329/200)*l*w+w^2/2≤(83/8)*n+x*l-w+882)
    (ok : let v := 8*t-1
          let u := x+15*t+(329/200)*v
          0<t ∧ 83/8≤8*t ∧ 882+v^2/2+u^2/(3359/10000)≤(8*t-83/8)*a) :
    15*l+8*w≤8*n := by
  obtain ⟨p,r,c⟩ := ok
  apply le_of_mul_le_mul_left _ p
  have one := sq_nonneg (w-(329/200)*l-(8*t-1))
  have two := sq_nonneg ((3359/20000)*l-(x+15*t+(329/200)*(8*t-1)))
  nlinarith only [one,two,q,c,mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr r)]

/- The two successive coarse densities reduce the maximum step, then force intervals. -/
set_option maxHeartbeats 2400000 in
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 2600 ≤ N) (hi : N < 3000) (g : Start N c L R F P T) :
    FrontierProfile.Gates N c L R (Omitted N c F).card ∧
    1000*L≤290*N ∧ 15*L+8*(L+(N-R))≤8*N ∧
    8*(Omitted N c F).card≤7*N ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 620*N < 1000*S.card := by
  have nlo : (2600:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(61/10)*Width N L R+882 := by
    have raw := FrontierBasic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have c14 : coefficient L ≤ 57 := (coefficient_at pos (show L < 2^14 by omega)).trans (by norm_num)
  have om := FrontierAvoiders.actual_omitted (by omega : 2600≤N) (by omega : N<2^12)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(33/4)*N := by
    have t : 4*((Omitted N c F).card:ℝ)≤33*N := by
      unfold Omitted
      exact_mod_cast (show 4*(TerminalDeficit51.OmittedAvoiders N 12 F (c:ℤ)).card≤33*N by omega)
    linarith only [t]
  have raw := cost 57 (33/4) c14 init
  have first := project nlo (Nat.cast_nonneg L) hw raw (492/1000) (828/1000) (by norm_num [Check,Test])
  have size : 1000*L<492*N := by exact_mod_cast (show 1000*(L:ℝ)<492*N by linarith only [first.1])
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg L) hw (cost (207/5) (33/4) c11 init)
    (441/1000) (744/1000) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤744*N/1000 := by
    unfold Width at broad
    linarith only [broad.2]
  have size2 : 1000*L<441*N := by exact_mod_cast (show 1000*(L:ℝ)<441*N by linarith only [broad.1])
  have pc := price pos (by omega)
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => FrontierRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have large := FrontierDensity.raise (m:=11) (z:=85758209/153679680) (t:=205)
    (h:=750+24+(29/9)*(91/10)) (e:=91/10) lo hi g small pc
    (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))) s11 (by
      norm_num [CoverExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (.inr ⟨by decide,_,293/10,LatticeExterior.start,by convert FrontierSquare.start using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := large S hs h; omega)
  have fourth := FrontierDensity.raise (m:=4) (z:=61/144) (t:=290)
    (h:=560+25+5*(167/20)) (e:=167/20) lo hi g small pc (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 (by
      norm_num [CoverExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inr (.inr ⟨by decide,_,243/10,LatticeExterior.four,by convert FrontierSquare.four using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := fourth S hs h; omega)
  have more := FrontierDensity.raise (m:=3) (z:=13/36) (t:=370) (h:=437+25+5*(33/4)) (e:=33/4)
    lo hi g small pc (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [CoverExterior.extra] using init)
    (.inr (.inr ⟨by decide,_,99/5,LatticeExterior.three,by convert FrontierSquare.three using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have less := FrontierDensity.fewer (v:=5) (t:=370) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => more S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := more S hs h; omega)
  have half := FrontierDensity.raise (m:=2) (z:=1/4) (t:=502) (h:=307) (e:=5) lo hi g small pc
    (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [CoverExterior.extra] using less)
    (.inr (.inr ⟨by decide,_,57/4,LatticeExterior.two,by convert FrontierSquare.two using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have three := FrontierDensity.fewer (v:=27/10) (t:=502) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => half S (sub hs) (Finset.mem_filter.mp hs).2)
  have unit := SourceDensity.unit g (fun S hs h => by have := half S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have density := FrontierDensity.raise (m:=1) (z:=0) (t:=620) (h:=131+25+5*(27/10)) (e:=27/10)
    lo hi g small pc (.inl ⟨rfl,rfl⟩) s1 (by simpa [CoverExterior.extra] using three)
    (.inr (.inl ⟨7,by convert FrontierSquare.unit using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have lr : L<R := by
    exact_mod_cast (show (L:ℝ)<R by linarith only [w,nlo])
  obtain ⟨gates,rooted⟩ := FrontierProfile.profile lo (by omega) lr g unit small c11
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have count := FrontierWindow.dense_crooked (k:=(29*N+49)/50) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := density S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have e : 8*((Omitted N c F).card:ℝ)≤7*N := by
    exact_mod_cast (show 8*(Omitted N c F).card≤7*N by omega)
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  suffices result : (1000:ℝ)*L≤290*N ∧ 15*(L:ℝ)+8*Width N L R≤8*N by
    rw [width] at result
    exact ⟨gates,by exact_mod_cast result.1,by exact_mod_cast result.2,by omega,
      unit,fun S hs h => by have := density S hs h; omega⟩
  by_cases edge : (2:ℝ)*L/5+11≤(N:ℝ)-R
  swap
  · have span : Width N L R≤7*L/5+11 := by unfold Width; linarith only [edge]
    have sub := mul_le_mul_of_nonneg_right
      (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
      (sub_nonneg.mpr (by exact_mod_cast g.right_ground : (R:ℝ)≤N))
    have p : (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (83/8)*N+(419/10)*L-Width N L R+882 := by
      dsimp only [FrontierProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
        Width] at gates ⊢
      nlinarith only [gates,sub,e,Nat.cast_nonneg (α:=ℝ) c]
    have sharp : (L:ℝ)<(29/100)*N := by
      apply below nlo (Nat.cast_nonneg _) _
        (by norm_num [Test] : Test (9119/80000) (419/10+(49/200)*11) (83/8) 882 (29/100))
      nlinarith only [sq_nonneg (Width N L R-7*L/5),mul_le_mul_of_nonneg_left span
        (Nat.cast_nonneg (α:=ℝ) L),p,hw]
    constructor <;> linarith only [sharp,span,nlo]
  have derive (x h : ℝ) (up : Harmonic c≤h) (low : 29/4≤h)
      (price : coefficient L-Harmonic L+h≤x+511/50) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (83/8)*N+x*L-Width N L R+882 := by
    linarith only [rooted x h up low price edge,e]
  have coarse := derive 32 (823/100)
    ((HarmonicSharp39.actual_harmonic_tight c 11 (by have := g.root_left; omega)).trans (by norm_num))
    (by norm_num) (by linarith only [DoubleProfile.local_price pos small])
  have lc := project nlo (Nat.cast_nonneg L) hw (x:=32) (y:=-1) (r:=83/8)
    (by linarith only [coarse]) (31/100) (51/100) (by norm_num [Check,Test])
  have lim : 100*L≤31*N := by exact_mod_cast (show 100*(L:ℝ)≤31*N by linarith only [lc.1])
  obtain ⟨hH,hc⟩ := final_price pos (by omega)
  have final := derive (271/10) (38/5) ((harmonic_mono g.root_left.le).trans hH)
    (by norm_num) (by linarith only [hc])
  have pr := project nlo (Nat.cast_nonneg L) hw (x:=271/10) (y:=-1) (r:=83/8)
    (by linarith only [final]) (288/1000) (49/100) (by norm_num [Check,Test])
  have left : (1000:ℝ)*L≤288*N := by linarith only [pr.1]
  refine ⟨by linarith only [left,nlo],?_⟩
  by_cases high : 2700≤N
  · exact inclined (t:=18/5) (show (2700:ℝ)≤N by exact_mod_cast high) final (by norm_num)
  have l : 1000*L≤288*N := by exact_mod_cast left
  obtain ⟨hH,hc⟩ := small_price pos (by omega)
  have localBound := derive (126/5) (184/25) ((harmonic_mono g.root_left.le).trans hH) (by norm_num) hc
  exact inclined (t:=7/2) nlo localBound (by norm_num)

#print axioms actual
end
end JSP233.FrontierAxes
