module

public import Erdos272.Retention.N750.SpanProfile
public import Erdos272.Arithmetic.N750.SpanWeights
public import Erdos272.Retention.N750.SpanAvoiders

@[expose] public section
namespace JSP233.SpanAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤750*a*t ∧ 0≤750*a*t^2-b*t-r ∧ d<750*(750*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 750≤n) (hu : 0≤u)
    (p : a*u^2≤b*u+r*n+d) (ok : Test a b r d t) : u<t*n := by
  obtain ⟨ha,ht,tilt,pos,limit⟩ := ok
  have hn : 0≤n := by linarith only [lo]
  have rate : 0≤a*(u+t*n)-b := by
    nlinarith only [tilt,mul_nonneg ha hu,mul_le_mul_of_nonneg_right lo (mul_nonneg ha ht)]
  by_contra! h
  have q := mul_nonneg (sub_nonneg.mpr h) rate
  have v := mul_nonneg (sub_nonneg.mpr lo) (mul_nonneg (mul_nonneg ha (sq_nonneg t)) hn)
  nlinarith only [q,v,mul_nonneg (sub_nonneg.mpr lo) pos,limit,p]

def Check (d r x y a b : ℝ) : Prop :=
  Test (3359/40000) (x+(329/200)*y) r (d+y^2/2) a ∧
  Test (2921/100000) (y+(329/200)*x/(114959/40000)) r (d+x^2/(114959/20000)) b

theorem project {n l w d r x y : ℝ} (lo : 750≤n) (hl : 0≤l) (hw : 0≤w)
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
    (lo : 750 ≤ N) (hi : N < 764) (g : Start N c L R F P T) :
    SpanSquare.Gate N L ((N:ℝ)-R) c 0 0 0 (Omitted N c F).card ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 577*N < 1000*S.card := by
  have nlo : (750:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have om := SpanAvoiders.actual_omitted (by omega : 750≤N) (by omega : N<764)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(787/100)*N := by
    have v : 100*((Omitted N c F).card:ℝ)≤787*N := by
      unfold Omitted
      exact_mod_cast om
    linarith only [v]
  have lim : L≤1050 := (g.left_right.trans g.right_ground).trans (by omega)
  have pc := VisibleProfile.harmonic lim
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => SpanRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have early := (SpanProfile.early lo hi g (p:=0) (u3:=0) (.inl rfl) (.inl rfl) (z:=85758209/153679680)
    (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 lim pc)
  have seed := early.1 (by norm_num) le_rfl
  have mid := project nlo (Nat.cast_nonneg L) hw (d:=485) (r:=1671/100) (x:=3042/100) (y:=103/100) (by
    norm_num [FocalExterior.extra,Width] at seed ⊢
    linarith only [seed,init]) (84/100) (142/100) (by norm_num [Check,Test])
  have slim : 100*L<84*N := by exact_mod_cast (show 100*(L:ℝ)<84*N by linarith only [mid.1])
  have smallL : L≤680 := by omega
  have gate := early.2.1 smallL (by norm_num) (by norm_num [ExclusiveSquare.rebate])
  have prelim := project nlo (Nat.cast_nonneg L) hw (d:=188) (r:=1544/100) (x:=777/100) (y:=153/100) (by
    norm_num [FocalExterior.extra,Width] at gate ⊢
    linarith only [gate,init]) (590/1000) (999/1000) (by norm_num [Check,Test])
  have lt : L<R := by
    unfold Width at prelim
    exact_mod_cast (show (L:ℝ)<R by linarith only [prelim.2,nlo])
  have u : 1000*L<590*N := by exact_mod_cast (show 1000*(L:ℝ)<590*N by linarith only [prelim.1])
  have openGate := early.2.2.1 lt (by omega) (by norm_num) (by norm_num [ExclusiveSquare.rebate])
  have narrow := project nlo (Nat.cast_nonneg L) hw (d:=188) (r:=1444/100) (x:=300/100) (y:=153/100) (by
    norm_num [FocalExterior.extra,Width] at openGate ⊢
    linarith only [openGate,init]) (530/1000) (915/1000) (by norm_num [Check,Test])
  have tight : 1000*L<530*N := by exact_mod_cast (show 1000*(L:ℝ)<530*N by linarith only [narrow.1])
  have strict := early.2.2.2 lt smallL tight (.inr ⟨rfl,rfl⟩)
  have fine := project nlo (Nat.cast_nonneg L) hw (d:=222) (r:=1444/100) (x:=46/100) (y:=153/100) (by
    norm_num [SpanSquare.Gate,SpanSquare.X,SpanSquare.Y,SpanSquare.V,SpanSquare.rate,
      SpanSquare.slope,SpanSquare.cost,ChainHead.factor,ChainDivisor.gain,ReachExterior.tax,
      Dual1310Window.loss,FocalExterior.extra,Width] at strict ⊢
    have lc : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
    have lb : (R:ℝ)≤N := by exact_mod_cast g.right_ground
    have nn : 0≤(if R-c-1<110 then (c:ℝ) else 0) := by split <;> positivity
    linarith only [strict,nn,init,lc,Nat.cast_nonneg (α:=ℝ) L,sq_nonneg ((L:ℝ)-c-20),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (sub_nonneg.mpr lc),
      mul_nonneg (sub_nonneg.mpr lc) (sub_nonneg.mpr lb)]) (515/1000) (865/1000) (by norm_num [Check,Test])
  have wide : 110≤R-c-1 := by
    by_contra! fail
    have finer := project nlo (Nat.cast_nonneg L) hw (d:=252) (r:=1444/100) (x:=-50/100) (y:=153/100) (by
      norm_num [SpanSquare.Gate,SpanSquare.X,SpanSquare.Y,SpanSquare.V,SpanSquare.rate,
        SpanSquare.slope,SpanSquare.cost,ChainHead.factor,ChainDivisor.gain,ReachExterior.tax,
        Dual1310Window.loss,FocalExterior.extra,Width] at strict ⊢
      simp only [ite_eq_left fail] at strict
      have lc : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
      have lb : (R:ℝ)≤N := by exact_mod_cast g.right_ground
      linarith only [strict,init,lc,Nat.cast_nonneg (α:=ℝ) L,sq_nonneg ((L:ℝ)-c-23),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (sub_nonneg.mpr lc),
        mul_nonneg (sub_nonneg.mpr lc) (sub_nonneg.mpr lb)]) (515/1000) (852/1000) (by norm_num [Check,Test])
    have w : (L:ℝ)+((N:ℝ)-R)≤852*N/1000 := by
      unfold Width at finer
      linarith only [finer.2]
    have d : 1000*(L+(N:ℝ))≤852*N+1000*R := by linarith only [w]
    have t : 1000*(L+N)≤852*N+1000*R := by exact_mod_cast d
    have := g.root_left
    omega
  have bound : 1000*L<515*N := by exact_mod_cast (show 1000*(L:ℝ)<515*N by linarith only [fine.1])
  have over127 := SpanDensity.raise (m:=11) (z:=85758209/153679680) (y:=65/1000) (t:=127) (h:=28107/100) (e:=787/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 init
    (.inr ⟨63,.inl ⟨rfl,rfl,rfl⟩,fun S hs h => by have := SpanRoot.actual_omitter_size lo hi g.legal g.near_card g.root hs h; omega⟩) SpanWeights.start (by decide) (by norm_num)
  have over144 := SpanDensity.raise (m:=11) (z:=85758209/153679680) (y:=66/1000) (t:=144) (h:=27094/100) (e:=787/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 init
    (.inr ⟨95,.inr (.inl ⟨rfl,rfl,rfl⟩),fun S hs h => by have := over127 S hs h; omega⟩) SpanWeights.seven (by decide) (by norm_num)
  have s6 := CoverDensity.step (m:=6) g (fun S hs h => by have := over144 S hs h; omega)
  have over202 := SpanDensity.raise (m:=6) (z:=61/144+1/25+1/36) (y:=67/1000) (t:=202) (h:=23197/100) (e:=787/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))) s6 init
    (.inr ⟨108,.inr (.inr ⟨rfl,rfl,rfl⟩),fun S hs h => by have := over144 S hs h; omega⟩) SpanWeights.six (by decide) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := over202 S hs h; omega)
  have over252 := SpanDensity.raise (m:=4) (z:=61/144) (y:=0/1000) (t:=252) (h:=20670/100) (e:=787/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 init
    (.inl (by norm_num)) SpanWeights.four (by decide) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := over252 S hs h; omega)
  have over315 := SpanDensity.raise (m:=3) (z:=13/36) (y:=0/1000) (t:=315) (h:=17259/100) (e:=787/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 init
    (.inl (by norm_num)) SpanWeights.three (by decide) (by norm_num)
  have omit315 := SpanAvoiders.fewer (v:=596/100) (t:=315) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over315 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over363 := SpanDensity.raise (m:=3) (z:=13/36) (y:=0/1000) (t:=363) (h:=14930/100) (e:=596/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 omit315
    (.inl (by norm_num)) SpanWeights.bridge (by decide) (by norm_num)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := over363 S hs h; omega)
  have omit363 := SpanAvoiders.fewer (v:=449/100) (t:=363) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over363 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over440 := SpanDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=440) (h:=11471/100) (e:=449/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 omit363
    (.inl (by norm_num)) SpanWeights.two (by decide) (by norm_num)
  have omit440 := SpanAvoiders.fewer (v:=306/100) (t:=440) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over440 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over482 := SpanDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=482) (h:=9810/100) (e:=306/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 omit440
    (.inl (by norm_num)) SpanWeights.twice (by decide) (by norm_num)
  have omit482 := SpanAvoiders.fewer (v:=255/100) (t:=482) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over482 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over497 := SpanDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=497) (h:=9247/100) (e:=255/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 omit482
    (.inl (by norm_num)) SpanWeights.third (by decide) (by norm_num)
  have omit497 := SpanAvoiders.fewer (v:=240/100) (t:=497) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over497 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over501 := SpanDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=501) (h:=9092/100) (e:=240/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 omit497
    (.inl (by norm_num)) SpanWeights.last (by decide) (by norm_num)
  have unit := SourceDensity.unit g (fun S hs h => by have := over501 S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have omit501 := SpanAvoiders.fewer (v:=236/100) (t:=501) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over501 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over561 := SpanDensity.raise (m:=1) (z:=0) (y:=0/1000) (t:=561) (h:=6943/100) (e:=236/100)
    lo hi g lt smallL bound wide (.inl ⟨rfl,rfl⟩) s1 omit501
    (.inl (by norm_num)) SpanWeights.unit (by decide) (by norm_num)
  have omit561 := SpanAvoiders.fewer (v:=188/100) (t:=561) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over561 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over577 := SpanDensity.raise (m:=1) (z:=0) (y:=0/1000) (t:=577) (h:=6464/100) (e:=188/100)
    lo hi g lt smallL bound wide (.inl ⟨rfl,rfl⟩) s1 omit561
    (.inl (by norm_num)) SpanWeights.finish (by decide) (by norm_num)
  have gate := (SpanProfile.early lo hi g (m:=1) (z:=0) (p:=0) (u3:=0) (.inl rfl) (.inl rfl)
    (.inl ⟨rfl,rfl⟩) s1 lim pc).2.2.2 lt smallL tight (.inl wide)
  exact ⟨by simpa [FocalExterior.extra] using gate,unit,over577⟩

#print axioms actual
end
end JSP233.SpanAxes
