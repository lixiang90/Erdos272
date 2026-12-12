module

public import Erdos272.Retention.N3000.LatticeBasic
public import Erdos272.Retention.N3000.LatticeProfile
public import Erdos272.Retention.N3000.LatticeDensity
public import Erdos272.Counting.N3000.LatticeKernel

@[expose] public section
namespace JSP233.LatticeAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤3000*a*t ∧ 0≤3000*a*t^2-b*t-r ∧ d<3000*(3000*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 3000≤n) (hu : 0≤u)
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

theorem project {n l w r x y : ℝ} (lo : 3000≤n) (hl : 0≤l) (hw : 0≤w)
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

theorem sharpen {n l w e x : ℝ} (nlo : 3000≤n) (hl : 0≤l) (hw : 0≤w)
    (h : Strong n l w e x) (r a b : ℝ) (less : e≤r*n)
    (ok : Check (10+r) x (-1) a b) (short : 7*a/5+11/3000≤b)
    (near : Test (9119/80000) (419/10+(49/200)*11) (21/2+r) 882 a) :
    l≤a*n ∧ w≤b*n := by
  rcases h with h|⟨span,p⟩
  · have ax := project nlo hl hw (by linarith only [h,less]) a b ok
    exact ⟨ax.1.le,ax.2.le⟩
  · have small : l<a*n := by
      apply below nlo hl _ near
      nlinarith only [sq_nonneg (w-7*l/5),mul_le_mul_of_nonneg_left span hl,span,p,less,hw]
    have tight := mul_le_mul_of_nonneg_right short (show 0≤n by linarith only [nlo])
    exact ⟨small.le,by linarith only [nlo,small,tight,span]⟩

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

/- The two successive coarse densities reduce the maximum step, then force intervals. -/
set_option maxHeartbeats 2400000 in
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 3000 ≤ N) (hi : N < 3400) (g : Start N c L R F P T) :
    LatticeProfile.Gates N c L R (Omitted N c F).card ∧
    1000*L≤267*N ∧ 1000*(L+(N-R))≤449*N ∧
    100*(Omitted N c F).card≤92*N ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 583*N < 1000*S.card := by
  have nlo : (3000:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(61/10)*Width N L R+882 := by
    have raw := LatticeBasic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have c14 : coefficient L ≤ 57 := (coefficient_at pos (show L < 2^14 by omega)).trans (by norm_num)
  have om := LatticeAvoiders.actual_omitted (by omega : 3000≤N) (by omega : N<2^12)
    g.root_mem g.legal g.near_card g.root
  have raw := cost 57 8 c14 (by unfold Omitted; exact_mod_cast om)
  have first := project nlo (Nat.cast_nonneg _) hw raw (442/1000) (744/1000) (by norm_num [Check,Test])
  have size : 1000*L<442*N := by exact_mod_cast (show 1000*(L:ℝ)<442*N by linarith only [first.1])
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg _) hw (cost (207/5) 8 c11 (by unfold Omitted; exact_mod_cast om))
    (399/1000) (673/1000) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤673*N/1000 := by
    unfold Width at broad
    linarith only [broad.2]
  have size2 : 1000*L<399*N := by exact_mod_cast (show 1000*(L:ℝ)<399*N by linarith only [broad.1])
  have pc := price pos (by omega)
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have init : ((Omitted N c F).card:ℝ)≤8*N := by unfold Omitted; exact_mod_cast om
  have s11 := fun S hs ap miss => LatticeRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have large := LatticeDensity.raise (m:=11) (z:=85758209/153679680) (t:=201) (h:=944) (e:=44/5) lo hi g small pc
    (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))) s11 (by
      norm_num [CoverExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (.inr ⟨by decide,_,163/5,LatticeExterior.start,by convert LatticeSquare.start using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := large S hs h; omega)
  have fourth := LatticeDensity.raise (m:=4) (z:=61/144) (t:=255) (h:=710+42+6*(81/10)) (e:=81/10)
    lo hi g small pc (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 (by
      norm_num [CoverExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inr (.inr ⟨by decide,_,293/10,LatticeExterior.four,by convert LatticeSquare.four using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := fourth S hs h; omega)
  have more := LatticeDensity.raise (m:=3) (z:=13/36) (t:=345) (h:=625) (e:=8) lo hi g small pc
    (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [CoverExterior.extra] using init)
    (.inr (.inr ⟨by decide,_,229/10,LatticeExterior.three,by convert LatticeSquare.three using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have less := LatticeDensity.fewer (v:=57/10) (t:=345) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => more S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := more S hs h; omega)
  have firstTwo := LatticeDensity.raise (m:=2) (z:=1/4) (t:=462) (h:=342+42+6*(57/10)) (e:=57/10) lo hi g small pc
    (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [CoverExterior.extra] using less)
    (.inr (.inr ⟨by decide,_,16,LatticeExterior.two,by convert LatticeSquare.two using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have tighter := LatticeDensity.fewer (v:=16/5) (t:=462) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => firstTwo S (sub hs) (Finset.mem_filter.mp hs).2)
  have half := LatticeDensity.raise (m:=2) (z:=1/4) (t:=501) (h:=299+42+6*(16/5)) (e:=16/5) lo hi g small pc
    (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [CoverExterior.extra] using tighter)
    (.inr (.inr ⟨by decide,_,16,LatticeExterior.two,by convert LatticeSquare.half using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have three := LatticeDensity.fewer (v:=3) (t:=501) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => half S (sub hs) (Finset.mem_filter.mp hs).2)
  have unit := SourceDensity.unit g (fun S hs h => by have := half S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have lr : L<R := by
    exact_mod_cast (show (L:ℝ)<R by linarith only [w,nlo])
  obtain ⟨gates,rooted⟩ := LatticeProfile.profile lo (by omega) lr g unit small c11
  have derive (x h : ℝ) (up : HarmonicAbel29.Harmonic c≤h) (low : 29/4≤h)
      (price : coefficient L-HarmonicAbel29.Harmonic L+h≤x+537/50) :
      Strong N L (Width N L R) (Omitted N c F).card x := by
    by_cases edge : (2:ℝ)*L/5+11≤(N:ℝ)-R
    · exact .inl (rooted x h up low price edge)
    · refine .inr ⟨by unfold Width; linarith only [edge],?_⟩
      have sub := mul_le_mul_of_nonneg_right
        (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
        (sub_nonneg.mpr (by exact_mod_cast g.right_ground : (R:ℝ)≤N))
      dsimp only [LatticeProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
        Width] at gates ⊢
      nlinarith only [gates,sub,Nat.cast_nonneg (α:=ℝ) c]
  have strong := derive 31 (823/100)
    ((HarmonicSharp39.actual_harmonic_tight c 11 (by have := g.root_left; omega)).trans (by norm_num))
    (by norm_num) (by linarith only [DoubleProfile.local_price pos small])
  have lower := LatticeDensity.raise (m:=1) (z:=0) (t:=570) (h:=256) (e:=3) lo hi g small pc (.inl ⟨rfl,rfl⟩) s1
    (by simpa [CoverExterior.extra] using three)
    (.inr (.inl ⟨81/10,by convert LatticeSquare.unit using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have two := LatticeDensity.fewer (v:=21/10) (t:=570) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => lower S (sub hs) (Finset.mem_filter.mp hs).2)
  have density := LatticeDensity.raise (m:=1) (z:=0) (t:=583) (h:=190+42+6*(21/10)) (e:=21/10) lo hi g small pc (.inl ⟨rfl,rfl⟩) s1
    (by simpa [CoverExterior.extra] using two)
    (.inr (.inl ⟨81/10,by convert LatticeSquare.one using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have count := LatticeWindow.dense_crooked (k:=(14*N+24)/25) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := density S (sub hs) (Finset.mem_filter.mp hs).2; constructor <;> omega)
  have e : 100*((Omitted N c F).card:ℝ)≤92*N := by exact_mod_cast (show 100*(Omitted N c F).card≤92*N by omega)
  have low : ((Omitted N c F).card:ℝ)≤(23/25)*N := by linarith only [e,nlo,hw]
  have sharp := sharpen nlo (Nat.cast_nonneg _) hw strong (23/25) (279/1000) (468/1000)
    low (by norm_num [Check,Test]) (by norm_num) (by norm_num [Test])
  have lc : 1000*L≤279*N := by exact_mod_cast (show 1000*(L:ℝ)≤279*N by linarith only [sharp.1])
  obtain ⟨hH,hc⟩ := final_price pos (by omega)
  have final := derive (53/2) (38/5) ((harmonic_mono g.root_left.le).trans hH) (by norm_num) hc
  have endgame := sharpen nlo (Nat.cast_nonneg _) hw final (23/25) (267/1000) (449/1000)
    low (by norm_num [Check,Test]) (by norm_num) (by norm_num [Test])
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  rw [width] at endgame
  refine ⟨gates,?_,?_,by omega,unit,fun S hs h => by have := density S hs h; omega⟩
  · exact_mod_cast (show 1000*(L:ℝ)≤267*N by linarith only [endgame.1])
  · exact_mod_cast (show 1000*((L+(N-R):ℕ):ℝ)≤449*N by linarith only [endgame.2])

#print axioms actual
end
end JSP233.LatticeAxes
