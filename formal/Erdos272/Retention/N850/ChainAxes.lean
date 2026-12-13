module

public import Erdos272.Retention.N850.ChainProfile
public import Erdos272.Arithmetic.N850.ChainWeights
public import Erdos272.Retention.N850.ChainAvoiders

@[expose] public section
namespace JSP233.ChainAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤850*a*t ∧ 0≤850*a*t^2-b*t-r ∧ d<850*(850*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 850≤n) (hu : 0≤u)
    (p : a*u^2≤b*u+r*n+d) (ok : Test a b r d t) : u<t*n := by
  obtain ⟨ha,ht,ChainSquare.slope,pos,limit⟩ := ok
  have hn : 0≤n := by linarith only [lo]
  have rate : 0≤a*(u+t*n)-b := by
    nlinarith only [ChainSquare.slope,mul_nonneg ha hu,mul_le_mul_of_nonneg_right lo (mul_nonneg ha ht)]
  by_contra! h
  have q := mul_nonneg (sub_nonneg.mpr h) rate
  have v := mul_nonneg (sub_nonneg.mpr lo) (mul_nonneg (mul_nonneg ha (sq_nonneg t)) hn)
  nlinarith only [q,v,mul_nonneg (sub_nonneg.mpr lo) pos,limit,p]

def Check (d r x y a b : ℝ) : Prop :=
  Test (3359/40000) (x+(329/200)*y) r (d+y^2/2) a ∧
  Test (2921/100000) (y+(329/200)*x/(114959/40000)) r (d+x^2/(114959/20000)) b

theorem project {n l w d r x y : ℝ} (lo : 850≤n) (hl : 0≤l) (hw : 0≤w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2≤r*n+x*l+y*w+d)
    (a b : ℝ) (ok : Check d r x y a b) : l<a*n ∧ w<b*n := by
  constructor
  · apply below lo hl _ ok.1
    nlinarith only [p,sq_nonneg (w-(329/200)*l-y)]
  · apply below lo hw _ ok.2
    nlinarith only [p,sq_nonneg ((114959/40000)*l-(329/200)*w-x),sq_nonneg w]

open HarmonicAbel29

set_option maxHeartbeats 3200000 in
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 850 ≤ N) (hi : N < 900) (g : Start N c L R F P T) :
    ChainSquare.Gate N L ((N:ℝ)-R) c 0 0 0 (Omitted N c F).card ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 574*N < 1000*S.card := by
  have nlo : (850:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have om := ChainAvoiders.actual_omitted (by omega : 850≤N) (by omega : N<900)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(775/100)*N := by
    have v : 100*((Omitted N c F).card:ℝ)≤775*N := by
      unfold Omitted
      exact_mod_cast om
    linarith only [v]
  have lim : L≤1050 := (g.left_right.trans g.right_ground).trans (by omega)
  have pc := VisibleProfile.harmonic lim
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => ChainRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have early := (ChainProfile.early lo hi g (p:=0) (u3:=0) (.inl rfl) (.inl rfl) (z:=85758209/153679680)
    (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 lim pc)
  have seed := early.1 (by norm_num) le_rfl
  have mid := project nlo (Nat.cast_nonneg L) hw (d:=485) (r:=1659/100) (x:=3042/100) (y:=103/100) (by
    norm_num [FocalExterior.extra,Width] at seed ⊢
    linarith only [seed,init]) (77/100) (130/100) (by norm_num [Check,Test])
  have slim : 100*L<77*N := by exact_mod_cast (show 100*(L:ℝ)<77*N by linarith only [mid.1])
  have smallL : L≤790 := by omega
  have gate := early.2.1 smallL (by norm_num) (by norm_num [ExclusiveSquare.rebate])
  have prelim := project nlo (Nat.cast_nonneg L) hw (d:=288) (r:=1612/100) (x:=1140/100) (y:=103/100) (by
    norm_num [FocalExterior.extra,Width] at gate ⊢
    linarith only [gate,init]) (582/1000) (990/1000) (by norm_num [Check,Test])
  have lt : L<R := by
    unfold Width at prelim
    exact_mod_cast (show (L:ℝ)<R by linarith only [prelim.2,nlo])
  have tight : 1000*L<582*N := by exact_mod_cast (show 1000*(L:ℝ)<582*N by linarith only [prelim.1])
  have strict := early.2.2 lt smallL tight (.inr ⟨rfl,rfl⟩)
  have fine := project nlo (Nat.cast_nonneg L) hw (d:=309) (r:=1447/100) (x:=4) (y:=153/100) (by
    norm_num [ChainSquare.Gate,ChainSquare.X,ChainSquare.Y,ChainSquare.V,ChainSquare.rate,
      ChainSquare.slope,ChainSquare.cost,ChainHead.factor,ChainDivisor.gain,ReachExterior.tax,
      Dual1310Window.loss,FocalExterior.extra,Width] at strict ⊢
    have lc : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
    have lb : (R:ℝ)≤N := by exact_mod_cast g.right_ground
    linarith only [strict,init,lc,Nat.cast_nonneg (α:=ℝ) L,sq_nonneg ((L:ℝ)-c-30),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (sub_nonneg.mpr lc),
      mul_nonneg (sub_nonneg.mpr lc) (sub_nonneg.mpr lb)]) (515/1000) (860/1000) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤860*N/1000 := by
    unfold Width at fine
    linarith only [fine.2]
  have wide : 110≤R-c-1 := by
    have d : 1000*(L+(N:ℝ))≤860*N+1000*R := by linarith only [w]
    have t : 1000*(L+N)≤860*N+1000*R := by exact_mod_cast d
    have := g.root_left
    omega
  have bound : 1000*L<515*N := by exact_mod_cast (show 1000*(L:ℝ)<515*N by linarith only [fine.1])
  have over127 := ChainDensity.raise (m:=11) (z:=85758209/153679680) (y:=0/1000) (t:=127) (h:=31769/100) (e:=867/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (by norm_num)) ChainWeights.start (by decide) (by norm_num)
  have s7 := CoverDensity.step (m:=7) g (fun S hs h => by have := over127 S hs h; omega)
  have over144 := ChainDensity.raise (m:=11) (z:=85758209/153679680) (y:=46/1000) (t:=144) (h:=30384/100) (e:=867/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inr ⟨rfl,rfl,s7⟩) ChainWeights.seven (by decide) (by norm_num)
  have s6 := CoverDensity.step (m:=6) g (fun S hs h => by have := over144 S hs h; omega)
  have over201 := ChainDensity.raise (m:=6) (z:=61/144+1/25+1/36) (y:=0/1000) (t:=201) (h:=26392/100) (e:=817/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))) s6 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (by norm_num)) ChainWeights.six (by decide) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := over201 S hs h; omega)
  have over251 := ChainDensity.raise (m:=4) (z:=61/144) (y:=0/1000) (t:=251) (h:=22808/100) (e:=783/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (by norm_num)) ChainWeights.four (by decide) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := over251 S hs h; omega)
  have over330 := ChainDensity.raise (m:=3) (z:=13/36) (y:=0/1000) (t:=330) (h:=18654/100) (e:=775/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (by norm_num)) ChainWeights.three (by decide) (by norm_num)
  have omit330 := ChainAvoiders.fewer (v:=539/100) (t:=330) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over330 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over350 := ChainDensity.raise (m:=3) (z:=13/36) (y:=0/1000) (t:=350) (h:=17500/100) (e:=539/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [FocalExterior.extra] using omit330)
    (.inl (by norm_num)) ChainWeights.bridge (by decide) (by norm_num)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := over350 S hs h; omega)
  have over420 := ChainDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=420) (h:=13892/100) (e:=539/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit330)
    (.inl (by norm_num)) ChainWeights.two (by decide) (by norm_num)
  have omit420 := ChainAvoiders.fewer (v:=333/100) (t:=420) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over420 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over474 := ChainDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=474) (h:=11430/100) (e:=333/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit420)
    (.inl (by norm_num)) ChainWeights.twice (by decide) (by norm_num)
  have omit474 := ChainAvoiders.fewer (v:=262/100) (t:=474) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over474 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over494 := ChainDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=494) (h:=10562/100) (e:=262/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit474)
    (.inl (by norm_num)) ChainWeights.third (by decide) (by norm_num)
  have omit494 := ChainAvoiders.fewer (v:=241/100) (t:=494) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over494 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over501 := ChainDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=501) (h:=10300/100) (e:=241/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit494)
    (.inl (by norm_num)) ChainWeights.last (by decide) (by norm_num)
  have unit := SourceDensity.unit g (fun S hs h => by have := over501 S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have omit501 := ChainAvoiders.fewer (v:=234/100) (t:=501) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over501 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over554 := ChainDensity.raise (m:=1) (z:=0) (y:=0/1000) (t:=554) (h:=7958/100) (e:=234/100)
    lo hi g lt smallL bound wide (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit501)
    (.inl (by norm_num)) ChainWeights.unit (by decide) (by norm_num)
  have omit554 := ChainAvoiders.fewer (v:=192/100) (t:=554) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over554 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over574 := ChainDensity.raise (m:=1) (z:=0) (y:=0/1000) (t:=574) (h:=7384/100) (e:=192/100)
    lo hi g lt smallL bound wide (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit554)
    (.inl (by norm_num)) ChainWeights.finish (by decide) (by norm_num)
  have gate := (ChainProfile.early lo hi g (m:=1) (z:=0) (p:=0) (u3:=0) (.inl rfl) (.inl rfl)
    (.inl ⟨rfl,rfl⟩) s1 lim pc).2.2 lt smallL tight (.inl wide)
  exact ⟨by simpa [FocalExterior.extra] using gate,unit,over574⟩

#print axioms actual
end
end JSP233.ChainAxes
