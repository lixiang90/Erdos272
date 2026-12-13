module

public import Erdos272.Retention.N800.TransferProfile
public import Erdos272.Arithmetic.N800.TransferWeights
public import Erdos272.Retention.N800.TransferAvoiders

@[expose] public section
namespace JSP233.TransferAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤800*a*t ∧ 0≤800*a*t^2-b*t-r ∧ d<800*(800*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 800≤n) (hu : 0≤u)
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

theorem project {n l w d r x y : ℝ} (lo : 800≤n) (hl : 0≤l) (hw : 0≤w)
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
    (lo : 800 ≤ N) (hi : N < 850) (g : Start N c L R F P T) :
    TransferSquare.Gate N L ((N:ℝ)-R) c 0 0 0 (Omitted N c F).card ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 576*N < 1000*S.card := by
  have nlo : (800:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have om := TransferAvoiders.actual_omitted (by omega : 800≤N) (by omega : N<850)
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
  have s11 := fun S hs ap miss => TransferRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have early := (TransferProfile.early lo hi g (p:=0) (u3:=0) (.inl rfl) (.inl rfl) (z:=85758209/153679680)
    (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 lim pc)
  have seed := early.1 (by norm_num) le_rfl
  have mid := project nlo (Nat.cast_nonneg L) hw (d:=485) (r:=1659/100) (x:=3042/100) (y:=103/100) (by
    norm_num [FocalExterior.extra,Width] at seed ⊢
    linarith only [seed,init]) (80/100) (135/100) (by norm_num [Check,Test])
  have slim : 100*L<80*N := by exact_mod_cast (show 100*(L:ℝ)<80*N by linarith only [mid.1])
  have smallL : L≤680 := by omega
  have gate := early.2.1 smallL (by norm_num) (by norm_num [ExclusiveSquare.rebate])
  have prelim := project nlo (Nat.cast_nonneg L) hw (d:=188) (r:=1590/100) (x:=810/100) (y:=153/100) (by
    norm_num [FocalExterior.extra,Width] at gate ⊢
    linarith only [gate,init]) (580/1000) (990/1000) (by norm_num [Check,Test])
  have lt : L<R := by
    unfold Width at prelim
    exact_mod_cast (show (L:ℝ)<R by linarith only [prelim.2,nlo])
  have u : 1000*L<580*N := by exact_mod_cast (show 1000*(L:ℝ)<580*N by linarith only [prelim.1])
  have openGate := early.2.2.1 lt (by omega) (by norm_num) (by norm_num [ExclusiveSquare.rebate])
  have narrow := project nlo (Nat.cast_nonneg L) hw (d:=188) (r:=1490/100) (x:=410/100) (y:=153/100) (by
    norm_num [FocalExterior.extra,Width] at openGate ⊢
    linarith only [openGate,init]) (540/1000) (900/1000) (by norm_num [Check,Test])
  have tight : 1000*L<540*N := by exact_mod_cast (show 1000*(L:ℝ)<540*N by linarith only [narrow.1])
  have strict := early.2.2.2 lt smallL tight (.inr ⟨rfl,rfl⟩)
  have fine := project nlo (Nat.cast_nonneg L) hw (d:=238) (r:=1447/100) (x:=112/100) (y:=153/100) (by
    norm_num [TransferSquare.Gate,TransferSquare.X,TransferSquare.Y,TransferSquare.V,TransferSquare.rate,
      TransferSquare.slope,TransferSquare.cost,ChainHead.factor,ChainDivisor.gain,ReachExterior.tax,
      Dual1310Window.loss,FocalExterior.extra,Width] at strict ⊢
    have lc : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
    have lb : (R:ℝ)≤N := by exact_mod_cast g.right_ground
    linarith only [strict,init,lc,Nat.cast_nonneg (α:=ℝ) L,sq_nonneg ((L:ℝ)-c-20),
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
  have over127 := TransferDensity.raise (m:=11) (z:=85758209/153679680) (y:=0/1000) (t:=127) (h:=29804/100) (e:=867/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (by norm_num)) TransferWeights.start (by decide) (by norm_num)
  have s7 := CoverDensity.step (m:=7) g (fun S hs h => by have := over127 S hs h; omega)
  have over144 := TransferDensity.raise (m:=11) (z:=85758209/153679680) (y:=46/1000) (t:=144) (h:=28544/100) (e:=867/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inr ⟨rfl,rfl,s7⟩) TransferWeights.seven (by decide) (by norm_num)
  have s6 := CoverDensity.step (m:=6) g (fun S hs h => by have := over144 S hs h; omega)
  have over201 := TransferDensity.raise (m:=6) (z:=61/144+1/25+1/36) (y:=0/1000) (t:=201) (h:=24784/100) (e:=817/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))) s6 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (by norm_num)) TransferWeights.six (by decide) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := over201 S hs h; omega)
  have over251 := TransferDensity.raise (m:=4) (z:=61/144) (y:=0/1000) (t:=251) (h:=21497/100) (e:=783/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (by norm_num)) TransferWeights.four (by decide) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := over251 S hs h; omega)
  have over327 := TransferDensity.raise (m:=3) (z:=13/36) (y:=0/1000) (t:=327) (h:=17694/100) (e:=775/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (by norm_num)) TransferWeights.three (by decide) (by norm_num)
  have omit327 := TransferAvoiders.fewer (v:=551/100) (t:=327) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over327 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over361 := TransferDensity.raise (m:=3) (z:=13/36) (y:=0/1000) (t:=361) (h:=15412/100) (e:=551/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [FocalExterior.extra] using omit327)
    (.inl (by norm_num)) TransferWeights.bridge (by decide) (by norm_num)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := over361 S hs h; omega)
  have omit361 := TransferAvoiders.fewer (v:=452/100) (t:=361) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over361 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over433 := TransferDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=433) (h:=12318/100) (e:=452/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit361)
    (.inl (by norm_num)) TransferWeights.two (by decide) (by norm_num)
  have omit433 := TransferAvoiders.fewer (v:=315/100) (t:=433) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over433 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over480 := TransferDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=480) (h:=10504/100) (e:=315/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit433)
    (.inl (by norm_num)) TransferWeights.twice (by decide) (by norm_num)
  have omit480 := TransferAvoiders.fewer (v:=256/100) (t:=480) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over480 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over496 := TransferDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=496) (h:=9858/100) (e:=256/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit480)
    (.inl (by norm_num)) TransferWeights.third (by decide) (by norm_num)
  have omit496 := TransferAvoiders.fewer (v:=240/100) (t:=496) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over496 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over501 := TransferDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=501) (h:=9666/100) (e:=240/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit496)
    (.inl (by norm_num)) TransferWeights.last (by decide) (by norm_num)
  have unit := SourceDensity.unit g (fun S hs h => by have := over501 S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have omit501 := TransferAvoiders.fewer (v:=235/100) (t:=501) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over501 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over561 := TransferDensity.raise (m:=1) (z:=0) (y:=0/1000) (t:=561) (h:=7408/100) (e:=235/100)
    lo hi g lt smallL bound wide (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit501)
    (.inl (by norm_num)) TransferWeights.unit (by decide) (by norm_num)
  have omit561 := TransferAvoiders.fewer (v:=188/100) (t:=561) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over561 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over576 := TransferDensity.raise (m:=1) (z:=0) (y:=0/1000) (t:=576) (h:=6924/100) (e:=188/100)
    lo hi g lt smallL bound wide (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit561)
    (.inl (by norm_num)) TransferWeights.finish (by decide) (by norm_num)
  have gate := (TransferProfile.early lo hi g (m:=1) (z:=0) (p:=0) (u3:=0) (.inl rfl) (.inl rfl)
    (.inl ⟨rfl,rfl⟩) s1 lim pc).2.2.2 lt smallL tight (.inl wide)
  exact ⟨by simpa [FocalExterior.extra] using gate,unit,over576⟩

#print axioms actual
end
end JSP233.TransferAxes
