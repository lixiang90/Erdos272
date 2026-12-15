module

public import Erdos272.Retention.N699.CenterProfile
public import Erdos272.Arithmetic.N699.CenterWeights
public import Erdos272.Counting.N699.CenterKernel
public import Erdos272.Retention.N699.CenterAvoiders

@[expose] public section
namespace JSP233.CenterAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤699*a*t ∧ 0≤699*a*t^2-b*t-r ∧ d<699*(699*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 699≤n) (hu : 0≤u)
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
  Test (29219/1000000) (y+(329/200)*x/(114959/40000)) r (d+x^2/(114959/20000)) b

theorem project {n l w d r x y : ℝ} (lo : 699≤n) (hl : 0≤l) (hw : 0≤w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2≤r*n+x*l+y*w+d)
    (a b : ℝ) (ok : Check d r x y a b) : l<a*n ∧ w<b*n := by
  constructor
  · apply below lo hl _ ok.1
    nlinarith only [p,sq_nonneg (w-(329/200)*l-y)]
  · apply below lo hw _ ok.2
    nlinarith only [p,sq_nonneg ((114959/40000)*l-(329/200)*w-x),sq_nonneg w]

open HarmonicAbel29 GapCoreMoment

private theorem empty {F : Finset (Finset ℤ)} {c m : ℕ}
    (up : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S≤m) : (HighSteps F c m).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S h
  obtain ⟨mem,miss⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
  exact (Finset.mem_filter.mp h).2 (up S (Finset.mem_filter.mp mem).1 (Finset.mem_filter.mp mem).2 miss)

set_option maxHeartbeats 3400000 in
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 699 ≤ N) (hi : N < 704) (g : Start N c L R F P T) :
    GapCoreSquare.Gate N L ((N:ℝ)-R) c 0 0 0 (Omitted N c F).card ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 579*N < 1000*S.card := by
  have nlo : (699:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have om := CenterAvoiders.actual_omitted (by omega : 699≤N) (by omega : N<704)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(800/100)*N := by
    have v : 100*((Omitted N c F).card:ℝ)≤800*N := by
      unfold Omitted
      exact_mod_cast om
    linarith only [v]
  have lim : L≤1050 := (g.left_right.trans g.right_ground).trans (by omega)
  have pc := VisibleProfile.harmonic lim
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => CenterRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have early := (CenterProfile.early lo hi g (p:=0) (u3:=0) (.inl rfl) (.inl rfl) (z:=85758209/153679680)
    (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) lim pc)
  simp only [empty s11,Nat.cast_zero,add_zero] at early
  have seed := early.1 (by norm_num) le_rfl
  have mid := project nlo (Nat.cast_nonneg L) hw (d:=485) (r:=1684/100) (x:=3042/100) (y:=103/100) (by
    norm_num [FocalExterior.extra,Width] at seed ⊢
    linarith only [seed,init]) (886/1000) (149/100) (by norm_num [Check,Test])
  have slim : 1000*L<886*N := by exact_mod_cast (show 1000*(L:ℝ)<886*N by linarith only [mid.1])
  have smallL : L≤680 := by omega
  have gate := early.2.1 smallL (by norm_num) (by norm_num [ExclusiveSquare.rebate])
  have cutL : L≤442 := by
    have pre := project nlo (Nat.cast_nonneg L) hw (d:=204) (r:=1550/100) (x:=781/100) (y:=153/100) (by
      norm_num [FocalExterior.extra,Width] at gate ⊢
      split at gate <;> linarith only [gate,init,Nat.cast_nonneg (α:=ℝ) L])
      (62/100) (1039/1000) (by norm_num [Check,Test])
    have h : 100*L<62*N := by exact_mod_cast (show 100*(L:ℝ)<62*N by linarith only [pre.1])
    omega
  obtain ⟨closed,opened⟩ := early.2.2.1 cutL (by trivial) (by trivial) (by trivial)
  have prelim := project nlo (Nat.cast_nonneg L) hw (d:=298) (r:=1550/100) (x:=4) (y:=153/100) (by
    norm_num [FocalExterior.extra,Width] at closed ⊢
    linarith only [closed,init]) (590/1000) (999/1000) (by norm_num [Check,Test])
  have lt : L<R := by
    unfold Width at prelim
    exact_mod_cast (show (L:ℝ)<R by linarith only [prelim.2,nlo])
  have openGate := opened lt
  have narrow := project nlo (Nat.cast_nonneg L) hw (d:=238) (r:=1450/100) (x:=3/2) (y:=153/100) (by
    norm_num [FocalExterior.extra,Width] at openGate ⊢
    linarith only [openGate,init]) (540/1000) (916/1000) (by norm_num [Check,Test])
  have tight : 1000*L<540*N := by exact_mod_cast (show 1000*(L:ℝ)<540*N by linarith only [narrow.1])
  have strict := early.2.2.2 lt smallL tight (.inr (by simp)) (.inr (by simp)) 0 (.inl rfl)
  norm_num [GapCoreSquare.Gate,GapCoreSquare.X,GapCoreSquare.Y,GapCoreSquare.V,
    GapCoreSquare.rate,GapCoreSquare.slope,GapCoreSquare.cost,ChainHead.factor,FlankDivisor.gain,
    ReachExterior.tax,Dual1310Window.loss,FocalExterior.extra,Width] at strict
  have lc : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have lb : (R:ℝ)≤N := by exact_mod_cast g.right_ground
  have cross := mul_nonneg (sub_nonneg.mpr lc) (sub_nonneg.mpr lb)
  have root := mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (sub_nonneg.mpr lc)
  have cp := Nat.cast_nonneg (α:=ℝ) c
  have lp := Nat.cast_nonneg (α:=ℝ) L
  have pri : (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2≤
      (1450/100)*N-(25/100)*L+(153/100)*Width N L R+234 := by
    dsimp only [Width]
    split_ifs at strict <;>
      linarith only [strict,init,lc,lp,cp,cross,root,sq_nonneg ((L:ℝ)-c-22)]
  have fine := project nlo lp hw (r:=1450/100) (x:=-25/100) (y:=153/100) (d:=234) (by linarith only [pri])
    (523/1000) (888/1000) (by norm_num [Check,Test])
  have smallC : c≤380 := by
    have h : 1000*L<523*N := by exact_mod_cast (show 1000*(L:ℝ)<523*N by linarith only [fine.1])
    have := g.root_left
    omega
  rw [ite_eq_left smallC] at strict
  -- If L is large, L-c is at least one. Keep this entire unit in
  -- the quadratic term before projecting. Small L is already harmless.
  have finer : (L:ℝ)<516/1000*N ∧ Width N L R<876/1000*N := by
    by_cases large : (45:ℝ)≤L
    · have step : (c:ℝ)+1≤L := by exact_mod_cast (show c+1≤L from g.root_left)
      have force := mul_nonneg (sub_nonneg.mpr step) (sub_nonneg.mpr large)
      apply project nlo lp hw (d:=161) (r:=1450/100) (x:=-82/100) (y:=153/100)
      · dsimp only [Width]
        linarith only [strict,init,step,lp,cross,force]
      · norm_num [Check,Test]
    constructor
    · linarith only [large,nlo]
    by_contra! u
    have bound : 612≤Width N L R := by linarith only [u,nlo]
    linarith only [pri,u,bound,lp,sq_nonneg (L:ℝ),
      mul_nonneg (sub_nonneg.mpr bound) hw,
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge large)) hw]
  have bound : 1000*L<518*N := by exact_mod_cast (show 1000*(L:ℝ)<518*N by linarith only [finer.1,nlo])
  have wide : 86≤R-c-1 := by
    unfold Width at finer
    have d : 1000*(L+(N:ℝ))≤876*N+1000*R := by linarith only [finer.2]
    have t : 1000*(L+N)≤876*N+1000*R := by exact_mod_cast d
    have := g.root_left
    omega
  have room : 340≤N-c := by
    have h : 1000*L<516*N := by exact_mod_cast (show 1000*(L:ℝ)<516*N by linarith only [finer.1])
    have := g.root_left
    omega
  have over85 (S) (hs : S∈F) (miss : (c:ℤ)∉S) : 85*N<1000*S.card := by
    have := CenterRoot.actual_omitter_size lo hi g.legal g.near_card g.root hs miss
    omega
  have combined {u m k : ℕ} {v e : ℝ} (sz : ∀ S∈F,(c:ℤ)∉S → u*N<1000*S.card)
      (o : ((Omitted N c F).card:ℝ)≤v*N) (ok : 0≤e-v ∧ (k:ℝ)≤699*(e-v))
      (ht : 1≤u*699/1000) (cap : (∑ d∈Finset.Ioc m 11,ProgressionLengths20258.tail (702/d) (u*699/1000))≤k) :
      ((Omitted N c F).card:ℝ)+(HighSteps F c m).card≤e*N := by
    have a := CenterMoment.high_bound (m:=m) lo hi g ht (fun S hs h => by
      have := (Nat.mul_le_mul_left u lo).trans_lt (sz S hs h)
      omega)
    have b : ((HighSteps F c m).card:ℝ)≤k := by exact_mod_cast a.trans cap
    linarith only [o,ok.2,b,mul_le_mul_of_nonneg_left nlo ok.1]
  have over114 := CenterDensity.raise (m:=6) (z:=61/144+1/25+1/36) (t:=114) (h:=27273/100) (e:=103477/10000)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))))
    (combined (k:=1641) over85 init (by norm_num) (by decide) (by decide +kernel))
    CenterWeights.start (by decide) (by norm_num)
  have over167 := CenterDensity.raise (m:=6) (z:=61/144+1/25+1/36) (t:=167) (h:=24075/100) (e:=84264/10000)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))))
    (combined (k:=298) over114 init (by norm_num) (by decide) (by decide +kernel))
    CenterWeights.six (by decide) (by norm_num)
  have over222 := CenterDensity.raise (m:=4) (z:=61/144) (t:=222) (h:=20969/100) (e:=84693/10000)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
    (combined (k:=328) over167 init (by norm_num) (by decide) (by decide +kernel))
    CenterWeights.four (by decide) (by norm_num)
  have over292 := CenterDensity.raise (m:=3) (z:=13/36) (t:=292) (h:=17303/100) (e:=83305/10000)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    (combined (k:=231) over222 init (by norm_num) (by decide) (by decide +kernel))
    CenterWeights.three (by decide) (by norm_num)
  have omit292 := CenterAvoiders.fewer (v:=6946/1000) (t:=292) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over292 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over347 := CenterDensity.raise (m:=2) (z:=1/4) (t:=347) (h:=14695/100) (e:=76556/10000)
    lo hi g lt smallL bound room smallC wide (.inr (.inl ⟨rfl,rfl⟩))
    (combined (k:=496) over292 omit292 (by norm_num) (by decide) (by decide +kernel))
    CenterWeights.bridge (by decide) (by norm_num)
  have omit347 := CenterAvoiders.fewer (v:=4878/1000) (t:=347) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over347 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over414 := CenterDensity.raise (m:=2) (z:=1/4) (t:=414) (h:=11593/100) (e:=48780/10000)
    lo hi g lt smallL bound room smallC wide (.inr (.inl ⟨rfl,rfl⟩))
    (combined (k:=0) over347 omit347 (by norm_num) (by decide) (by decide +kernel))
    CenterWeights.two (by decide) (by norm_num)
  have omit414 := CenterAvoiders.fewer (v:=3403/1000) (t:=414) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over414 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over458 := CenterDensity.raise (m:=2) (z:=1/4) (t:=458) (h:=9918/100) (e:=34030/10000)
    lo hi g lt smallL bound room smallC wide (.inr (.inl ⟨rfl,rfl⟩))
    (combined (k:=0) over414 omit414 (by norm_num) (by decide) (by decide +kernel))
    CenterWeights.twice (by decide) (by norm_num)
  have omit458 := CenterAvoiders.fewer (v:=2771/1000) (t:=458) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over458 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over510 := CenterDensity.raise (m:=1) (z:=0) (t:=510) (h:=7783/100) (e:=35264/10000)
    lo hi g lt smallL bound room smallC wide (.inl ⟨rfl,rfl⟩)
    (combined (k:=528) over458 omit458 (by norm_num) (by decide) (by decide +kernel))
    CenterWeights.unit (by decide) (by norm_num)
  have omit510 := CenterAvoiders.fewer (v:=2227/1000) (t:=510) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over510 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over556 := CenterDensity.raise (m:=1) (z:=0) (t:=556) (h:=6580/100) (e:=22270/10000)
    lo hi g lt smallL bound room smallC wide (.inl ⟨rfl,rfl⟩)
    (combined (k:=0) over510 omit510 (by norm_num) (by decide) (by decide +kernel))
    CenterWeights.third (by decide) (by norm_num)
  have omit556 := CenterAvoiders.fewer (v:=1870/1000) (t:=556) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over556 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over570 := CenterDensity.raise (m:=1) (z:=0) (t:=570) (h:=6243/100) (e:=18700/10000)
    lo hi g lt smallL bound room smallC wide (.inl ⟨rfl,rfl⟩)
    (combined (k:=0) over556 omit556 (by norm_num) (by decide) (by decide +kernel))
    CenterWeights.extra (by decide) (by norm_num)
  have law : Legal (Ground N) (Omitted N c F) :=
    ⟨fun S hs => g.legal.1 S (sub hs),fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have omit570 := CenterWindow.intermediate lo (by omega) law bad
    (fun S hs => over570 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over579 := CenterDensity.raise (m:=1) (z:=0) (t:=579) (h:=5560/100) (e:=10900/10000)
    lo hi g lt smallL bound room smallC wide (.inl ⟨rfl,rfl⟩)
    (combined (k:=0) over570 omit570 (by norm_num) (by decide) (by decide +kernel))
    CenterWeights.finish (by decide) (by norm_num)
  have unit := SourceDensity.unit g (fun S hs h => by have := over510 S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have gate := (CenterProfile.early lo hi g (m:=1) (z:=0) (p:=0) (u3:=0) (.inl rfl) (.inl rfl)
    (.inl ⟨rfl,rfl⟩) lim pc).2.2.2 lt smallL tight (.inl room) (.inl wide) 0 (.inl rfl)
  exact ⟨by simpa [FocalExterior.extra,empty s1,smallC] using gate,unit,over579⟩

#print axioms actual
end
end JSP233.CenterAxes
