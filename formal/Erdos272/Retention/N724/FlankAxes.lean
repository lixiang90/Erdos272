module

public import Erdos272.Retention.N724.FlankProfile
public import Erdos272.Arithmetic.N724.FlankWeights
public import Erdos272.Retention.N724.FlankAvoiders

@[expose] public section
namespace JSP233.FlankAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤724*a*t ∧ 0≤724*a*t^2-b*t-r ∧ d<724*(724*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 724≤n) (hu : 0≤u)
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

theorem project {n l w d r x y : ℝ} (lo : 724≤n) (hl : 0≤l) (hw : 0≤w)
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
    (lo : 724 ≤ N) (hi : N < 736) (g : Start N c L R F P T) :
    FlankSquare.Gate N L ((N:ℝ)-R) c 0 0 0 (Omitted N c F).card ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 578*N < 1000*S.card := by
  have nlo : (724:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have om := FlankAvoiders.actual_omitted (by omega : 724≤N) (by omega : N<736)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(795/100)*N := by
    have v : 100*((Omitted N c F).card:ℝ)≤795*N := by
      unfold Omitted
      exact_mod_cast om
    linarith only [v]
  have lim : L≤1050 := (g.left_right.trans g.right_ground).trans (by omega)
  have pc := VisibleProfile.harmonic lim
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => FlankRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have early := (FlankProfile.early lo hi g (p:=0) (u3:=0) (.inl rfl) (.inl rfl) (z:=85758209/153679680)
    (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 lim pc)
  have seed := early.1 (by norm_num) le_rfl
  have mid := project nlo (Nat.cast_nonneg L) hw (d:=485) (r:=1679/100) (x:=3042/100) (y:=103/100) (by
    norm_num [FocalExterior.extra,Width] at seed ⊢
    linarith only [seed,init]) (87/100) (146/100) (by norm_num [Check,Test])
  have slim : 100*L<87*N := by exact_mod_cast (show 100*(L:ℝ)<87*N by linarith only [mid.1])
  have smallL : L≤680 := by omega
  have gate := early.2.1 smallL (by norm_num) (by norm_num [ExclusiveSquare.rebate])
  have cutL : L≤455 := by
    have pre := project nlo (Nat.cast_nonneg L) hw (d:=204) (r:=1546/100) (x:=781/100) (y:=153/100) (by
      norm_num [FocalExterior.extra,Width] at gate ⊢
      split at gate <;> linarith only [gate,init,Nat.cast_nonneg (α:=ℝ) L])
      (61/100) (103/100) (by norm_num [Check,Test])
    have h : 100*L<61*N := by exact_mod_cast (show 100*(L:ℝ)<61*N by linarith only [pre.1])
    omega
  rw [ite_eq_left cutL] at gate
  have prelim := project nlo (Nat.cast_nonneg L) hw (d:=204) (r:=1546/100) (x:=662/100) (y:=153/100) (by
    norm_num [FocalExterior.extra,Width] at gate ⊢
    linarith only [gate,init]) (590/1000) (999/1000) (by norm_num [Check,Test])
  have lt : L<R := by
    unfold Width at prelim
    exact_mod_cast (show (L:ℝ)<R by linarith only [prelim.2,nlo])
  have openGate := early.2.2.1 lt cutL (by norm_num) (by norm_num [ExclusiveSquare.rebate])
  have narrow := project nlo (Nat.cast_nonneg L) hw (d:=188) (r:=1446/100) (x:=298/100) (y:=153/100) (by
    norm_num [FocalExterior.extra,Width] at openGate ⊢
    linarith only [openGate,init]) (540/1000) (916/1000) (by norm_num [Check,Test])
  have tight : 1000*L<540*N := by exact_mod_cast (show 1000*(L:ℝ)<540*N by linarith only [narrow.1])
  have strict := early.2.2.2 lt smallL tight (.inr ⟨rfl,rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)
  norm_num [FlankSquare.Gate,FlankSquare.X,FlankSquare.Y,FlankSquare.V,
    FlankSquare.rate,FlankSquare.slope,FlankSquare.cost,ChainHead.factor,FlankDivisor.gain,
    ReachExterior.tax,Dual1310Window.loss,FocalExterior.extra,Width] at strict
  have lc : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have lb : (R:ℝ)≤N := by exact_mod_cast g.right_ground
  have cross := mul_nonneg (sub_nonneg.mpr lc) (sub_nonneg.mpr lb)
  have root := mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (sub_nonneg.mpr lc)
  have cp := Nat.cast_nonneg (α:=ℝ) c
  have lp := Nat.cast_nonneg (α:=ℝ) L
  have pri : (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2≤
      (1446/100)*N-(25/100)*L+(153/100)*Width N L R+234 := by
    dsimp only [Width]
    split_ifs at strict <;>
      linarith only [strict,init,lc,lp,cp,cross,root,sq_nonneg ((L:ℝ)-c-22)]
  have fine := project nlo lp hw (r:=1446/100) (x:=-25/100) (y:=153/100) (d:=234) (by linarith only [pri])
    (515/1000) (875/1000) (by norm_num [Check,Test])
  have bound : 1000*L<515*N := by exact_mod_cast (show 1000*(L:ℝ)<515*N by linarith only [fine.1])
  have smallC : c≤380 := by have := g.root_left; omega
  have room : 350≤N-c := by have := g.root_left; omega
  have wide : 110≤R-c-1 := by
    by_contra! fail
    have far : (100:ℝ)≤(N:ℝ)-R := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 100+R≤N by have := g.root_left; omega)
    have finer := project nlo lp hw (d:=153) (r:=1446/100) (x:=-146/100) (y:=153/100) (by
      simp [room,fail,smallC] at strict
      dsimp only [Width]
      linarith only [strict,init,lc,lp,cp,root,cross,mul_nonneg lp (sub_nonneg.mpr lc),
        mul_nonneg (sub_nonneg.mpr lc) (sub_nonneg.mpr far)])
      (515/1000) (8494/10000) (by norm_num [Check,Test])
    unfold Width at finer
    have d : 10000*(L+(N:ℝ))≤8494*N+10000*R := by linarith only [finer.2]
    have t : 10000*(L+N)≤8494*N+10000*R := by exact_mod_cast d
    have := g.root_left
    omega
  have over126 := FlankDensity.raise (m:=11) (z:=85758209/153679680) (y:=65/1000) (t:=126) (h:=27276/100) (e:=795/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 init
    (.inr ⟨61,.inl ⟨rfl,rfl,rfl⟩,fun S hs h => by have := FlankRoot.actual_omitter_size lo hi g.legal g.near_card g.root hs h; omega⟩) FlankWeights.start (by decide) (by norm_num)
  have over145 := FlankDensity.raise (m:=11) (z:=85758209/153679680) (y:=66/1000) (t:=145) (h:=26269/100) (e:=795/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 init
    (.inr ⟨91,.inr (.inl ⟨rfl,rfl,rfl⟩),fun S hs h => by have := over126 S hs h; omega⟩) FlankWeights.seven (by decide) (by norm_num)
  have s6 := CoverDensity.step (m:=6) g (fun S hs h => by have := over145 S hs h; omega)
  have over202 := FlankDensity.raise (m:=6) (z:=61/144+1/25+1/36) (y:=67/1000) (t:=202) (h:=22472/100) (e:=795/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))) s6 init
    (.inr ⟨104,.inr (.inr ⟨rfl,rfl,rfl⟩),fun S hs h => by have := over145 S hs h; omega⟩) FlankWeights.six (by decide) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := over202 S hs h; omega)
  have over252 := FlankDensity.raise (m:=4) (z:=61/144) (y:=0/1000) (t:=252) (h:=20074/100) (e:=795/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 init
    (.inl (by norm_num)) FlankWeights.four (by decide) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := over252 S hs h; omega)
  have over310 := FlankDensity.raise (m:=3) (z:=13/36) (y:=0/1000) (t:=310) (h:=16922/100) (e:=795/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 init
    (.inl (by norm_num)) FlankWeights.three (by decide) (by norm_num)
  have omit310 := FlankAvoiders.fewer (v:=614/100) (t:=310) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over310 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over358 := FlankDensity.raise (m:=3) (z:=13/36) (y:=0/1000) (t:=358) (h:=14694/100) (e:=614/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 omit310
    (.inl (by norm_num)) FlankWeights.bridge (by decide) (by norm_num)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := over358 S hs h; omega)
  have omit358 := FlankAvoiders.fewer (v:=457/100) (t:=358) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over358 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over433 := FlankDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=433) (h:=11326/100) (e:=457/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inl ⟨rfl,rfl⟩)) s2 omit358
    (.inl (by norm_num)) FlankWeights.two (by decide) (by norm_num)
  have omit433 := FlankAvoiders.fewer (v:=311/100) (t:=433) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over433 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over472 := FlankDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=472) (h:=9727/100) (e:=311/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inl ⟨rfl,rfl⟩)) s2 omit433
    (.inl (by norm_num)) FlankWeights.twice (by decide) (by norm_num)
  have omit472 := FlankAvoiders.fewer (v:=261/100) (t:=472) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over472 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over490 := FlankDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=490) (h:=9119/100) (e:=261/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inl ⟨rfl,rfl⟩)) s2 omit472
    (.inl (by norm_num)) FlankWeights.third (by decide) (by norm_num)
  have omit490 := FlankAvoiders.fewer (v:=242/100) (t:=490) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over490 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over498 := FlankDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=498) (h:=8862/100) (e:=242/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inl ⟨rfl,rfl⟩)) s2 omit490
    (.inl (by norm_num)) FlankWeights.extra (by decide) (by norm_num)
  have omit498 := FlankAvoiders.fewer (v:=234/100) (t:=498) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over498 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over501 := FlankDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=501) (h:=8762/100) (e:=234/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inl ⟨rfl,rfl⟩)) s2 omit498
    (.inl (by norm_num)) FlankWeights.last (by decide) (by norm_num)
  have unit := SourceDensity.unit g (fun S hs h => by have := over501 S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have omit501 := FlankAvoiders.fewer (v:=231/100) (t:=501) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over501 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over562 := FlankDensity.raise (m:=1) (z:=0) (y:=0/1000) (t:=562) (h:=6676/100) (e:=231/100)
    lo hi g lt smallL bound room smallC wide (.inl ⟨rfl,rfl⟩) s1 omit501
    (.inl (by norm_num)) FlankWeights.unit (by decide) (by norm_num)
  have omit562 := FlankAvoiders.fewer (v:=183/100) (t:=562) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over562 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over578 := FlankDensity.raise (m:=1) (z:=0) (y:=0/1000) (t:=578) (h:=6200/100) (e:=183/100)
    lo hi g lt smallL bound room smallC wide (.inl ⟨rfl,rfl⟩) s1 omit562
    (.inl (by norm_num)) FlankWeights.finish (by decide) (by norm_num)
  have gate := (FlankProfile.early lo hi g (m:=1) (z:=0) (p:=0) (u3:=0) (.inl rfl) (.inl rfl)
    (.inl ⟨rfl,rfl⟩) s1 lim pc).2.2.2 lt smallL tight (.inl room) (.inl wide)
  exact ⟨by simpa [FocalExterior.extra,room,smallC,show ¬R-c-1<110 by omega] using gate,unit,over578⟩

#print axioms actual
end
end JSP233.FlankAxes
