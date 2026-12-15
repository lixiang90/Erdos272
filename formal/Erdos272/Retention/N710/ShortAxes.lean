module

public import Erdos272.Retention.N710.ShortProfile
public import Erdos272.Arithmetic.N710.ShortWeights
public import Erdos272.Retention.N710.ShortAvoiders

@[expose] public section
namespace JSP233.ShortAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤710*a*t ∧ 0≤710*a*t^2-b*t-r ∧ d<710*(710*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 710≤n) (hu : 0≤u)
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

theorem project {n l w d r x y : ℝ} (lo : 710≤n) (hl : 0≤l) (hw : 0≤w)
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

/-- Using the new line for the omitted sets gains 0.08 N in the profile. -/
private theorem room_of_raw {n l b c e : ℝ} (lo : 710≤n) (nonneg : 0≤b) (sep : c+1≤l)
    (init : e≤800/100*n)
    (raw : GapCoreSquare.Gate n l b c (85758209/153679680) 0 0
      (e+FocalExterior.extra 11 (l+b)-(60-5/2*(l-c)))) : c+349<n := by
  by_contra! short
  have left : 362≤l := by linarith only [lo,short,sep]
  have step : 0≤l-c-1 := by linarith only [sep]
  norm_num [GapCoreSquare.Gate,GapCoreSquare.X,GapCoreSquare.Y,GapCoreSquare.V,
    GapCoreSquare.rate,GapCoreSquare.slope,GapCoreSquare.cost,ChainHead.factor,FlankDivisor.gain,
    ReachExterior.tax,Dual1310Window.loss,FocalExterior.extra] at raw
  have cut : (23359/80000)*l^2-(129/200)*l*b+b^2/2 ≤
      (1450/100)*n+(706/1000)*l+(1444/1000)*b+10281/100 := by
    linarith only [raw,init,nonneg,step,mul_nonneg (sub_nonneg.mpr left) step,mul_nonneg nonneg step]
  linarith only [cut,left,short,sep,sq_nonneg (b-129/200*l-1444/1000),sq_nonneg (l-362)]

set_option maxHeartbeats 3400000 in
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 710 ≤ N) (hi : N < 712) (g : Start N c L R F P T) :
    GapCoreSquare.Gate N L ((N:ℝ)-R) c 0 0 0 (Omitted N c F).card ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 579*N < 1000*S.card := by
  have nlo : (710:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have om := ShortAvoiders.actual_omitted (by omega : 710≤N) (by omega : N<712)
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
  have s11 := fun S hs ap miss => ShortRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have early := (ShortProfile.early lo hi g (p:=0) (u3:=0) (.inl rfl) (.inl rfl) (z:=85758209/153679680)
    (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) lim pc)
  simp only [empty s11,Nat.cast_zero,add_zero] at early
  have seed := early.1 (by norm_num) le_rfl
  have mid := project nlo (Nat.cast_nonneg L) hw (d:=485) (r:=1684/100) (x:=3042/100) (y:=103/100) (by
    norm_num [FocalExterior.extra,Width] at seed ⊢
    linarith only [seed,init]) (88/100) (148/100) (by norm_num [Check,Test])
  have slim : 100*L<88*N := by exact_mod_cast (show 100*(L:ℝ)<88*N by linarith only [mid.1])
  have smallL : L≤680 := by omega
  have gate := early.2.1 smallL (by norm_num) (by norm_num [ExclusiveSquare.rebate])
  have cutL : L≤454 := by
    have pre := project nlo (Nat.cast_nonneg L) hw (d:=204) (r:=1550/100) (x:=781/100) (y:=153/100) (by
      norm_num [FocalExterior.extra,Width] at gate ⊢
      split at gate <;> linarith only [gate,init,Nat.cast_nonneg (α:=ℝ) L])
      (61/100) (1031/1000) (by norm_num [Check,Test])
    have h : 100*L<61*N := by exact_mod_cast (show 100*(L:ℝ)<61*N by linarith only [pre.1])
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
    (520/1000) (882/1000) (by norm_num [Check,Test])
  have smallC : c≤380 := by
    have h : 1000*L<520*N := by exact_mod_cast (show 1000*(L:ℝ)<520*N by linarith only [fine.1])
    have := g.root_left
    omega
  rw [ite_eq_left smallC] at strict
  have finer := project nlo lp hw (d:=245) (r:=1450/100) (x:=-65/100) (y:=153/100) (by
    dsimp only [Width]
    linarith only [strict,init,lc,lp,cp,cross,root,sq_nonneg ((L:ℝ)-c-23)])
    (516/1000) (876/1000) (by norm_num [Check,Test])
  have bound : 1000*L<516*N := by exact_mod_cast (show 1000*(L:ℝ)<516*N by linarith only [finer.1])
  have wide : 86≤R-c-1 := by
    unfold Width at finer
    have d : 1000*(L+(N:ℝ))≤876*N+1000*R := by linarith only [finer.2]
    have t : 1000*(L+N)≤876*N+1000*R := by exact_mod_cast d
    have := g.root_left
    omega
  have room : 350≤N-c := by
    have raw := early.2.2.2 lt smallL tight (.inr (by simp)) (.inr (by simp))
      (60-5/2*((L:ℝ)-c)) (.inr (by simp))
    rw [ite_eq_left smallC] at raw
    have cl : (c:ℝ)+1≤L := by exact_mod_cast g.root_left
    have size := room_of_raw (n:=(N:ℝ)) (by linarith only [nlo]) (sub_nonneg.mpr lb) cl init
      (by simpa only [Width,zero_mul,add_zero] using raw)
    have h : c+349<N := by exact_mod_cast size
    omega
  have over85 (S) (hs : S∈F) (miss : (c:ℤ)∉S) : 85*N<1000*S.card := by
    have := ShortRoot.actual_omitter_size lo hi g.legal g.near_card g.root hs miss
    omega
  have combined {u m k : ℕ} {v e : ℝ} (sz : ∀ S∈F,(c:ℤ)∉S → u*N<1000*S.card)
      (o : ((Omitted N c F).card:ℝ)≤v*N) (ok : 0≤e-v ∧ (k:ℝ)≤710*(e-v))
      (ht : 1≤u*710/1000) (cap : (∑ d∈Finset.Ioc m 11,ProgressionLengths20258.tail (710/d) (u*710/1000))≤k) :
      ((Omitted N c F).card:ℝ)+(HighSteps F c m).card≤e*N := by
    have a := ShortMoment.high_bound (m:=m) lo hi g ht (fun S hs h => by
      have := (Nat.mul_le_mul_left u lo).trans_lt (sz S hs h)
      omega)
    have b : ((HighSteps F c m).card:ℝ)≤k := by exact_mod_cast a.trans cap
    linarith only [o,ok.2,b,mul_le_mul_of_nonneg_left nlo ok.1]
  have over113 := ShortDensity.raise (m:=6) (z:=61/144+1/25+1/36) (t:=113) (h:=27454/100) (e:=1029/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))))
    (combined (k:=1621) over85 init (by norm_num) (by decide) (by decide +kernel))
    ShortWeights.start (by decide) (by norm_num)
  have over163 := ShortDensity.raise (m:=6) (z:=61/144+1/25+1/36) (t:=163) (h:=24367/100) (e:=842/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))))
    (combined (k:=298) over113 init (by norm_num) (by decide) (by decide +kernel))
    ShortWeights.six (by decide) (by norm_num)
  have over221 := ShortDensity.raise (m:=4) (z:=61/144) (t:=221) (h:=21250/100) (e:=859/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
    (combined (k:=416) over163 init (by norm_num) (by decide) (by decide +kernel))
    ShortWeights.four (by decide) (by norm_num)
  have over291 := ShortDensity.raise (m:=3) (z:=13/36) (t:=291) (h:=17490/100) (e:=836/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    (combined (k:=253) over221 init (by norm_num) (by decide) (by decide +kernel))
    ShortWeights.three (by decide) (by norm_num)
  have omit291 := ShortAvoiders.fewer (v:=699/100) (t:=291) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over291 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over341 := ShortDensity.raise (m:=2) (z:=1/4) (t:=341) (h:=14972/100) (e:=769/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inl ⟨rfl,rfl⟩))
    (combined (k:=496) over291 omit291 (by norm_num) (by decide) (by decide +kernel))
    ShortWeights.bridge (by decide) (by norm_num)
  have omit341 := ShortAvoiders.fewer (v:=506/100) (t:=341) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over341 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over406 := ShortDensity.raise (m:=2) (z:=1/4) (t:=406) (h:=12052/100) (e:=506/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inl ⟨rfl,rfl⟩))
    (combined (k:=0) over341 omit341 (by norm_num) (by decide) (by decide +kernel))
    ShortWeights.two (by decide) (by norm_num)
  have omit406 := ShortAvoiders.fewer (v:=354/100) (t:=406) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over406 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over452 := ShortDensity.raise (m:=2) (z:=1/4) (t:=452) (h:=10260/100) (e:=354/100)
    lo hi g lt smallL bound room smallC wide (.inr (.inl ⟨rfl,rfl⟩))
    (combined (k:=0) over406 omit406 (by norm_num) (by decide) (by decide +kernel))
    ShortWeights.twice (by decide) (by norm_num)
  have omit452 := ShortAvoiders.fewer (v:=285/100) (t:=452) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over452 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over504 := ShortDensity.raise (m:=1) (z:=0) (t:=504) (h:=8268/100) (e:=379/100)
    lo hi g lt smallL bound room smallC wide (.inl ⟨rfl,rfl⟩)
    (combined (k:=666) over452 omit452 (by norm_num) (by decide) (by decide +kernel))
    ShortWeights.unit (by decide) (by norm_num)
  have omit504 := ShortAvoiders.fewer (v:=229/100) (t:=504) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over504 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over554 := ShortDensity.raise (m:=1) (z:=0) (t:=554) (h:=6740/100) (e:=229/100)
    lo hi g lt smallL bound room smallC wide (.inl ⟨rfl,rfl⟩)
    (combined (k:=0) over504 omit504 (by norm_num) (by decide) (by decide +kernel))
    ShortWeights.third (by decide) (by norm_num)
  have omit554 := ShortAvoiders.fewer (v:=189/100) (t:=554) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over554 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over573 := ShortDensity.raise (m:=1) (z:=0) (t:=573) (h:=6255/100) (e:=189/100)
    lo hi g lt smallL bound room smallC wide (.inl ⟨rfl,rfl⟩)
    (combined (k:=0) over554 omit554 (by norm_num) (by decide) (by decide +kernel))
    ShortWeights.extra (by decide) (by norm_num)
  have omit573 := ShortAvoiders.fewer (v:=176/100) (t:=573) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over573 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over578 := ShortDensity.raise (m:=1) (z:=0) (t:=578) (h:=6118/100) (e:=176/100)
    lo hi g lt smallL bound room smallC wide (.inl ⟨rfl,rfl⟩)
    (combined (k:=0) over573 omit573 (by norm_num) (by decide) (by decide +kernel))
    ShortWeights.last (by decide) (by norm_num)
  have omit578 := ShortAvoiders.fewer (v:=173/100) (t:=578) (by decide) (by norm_num) lo hi g.legal sub bad
    (fun S hs => over578 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over579 := ShortDensity.raise (m:=1) (z:=0) (t:=579) (h:=6089/100) (e:=173/100)
    lo hi g lt smallL bound room smallC wide (.inl ⟨rfl,rfl⟩)
    (combined (k:=0) over578 omit578 (by norm_num) (by decide) (by decide +kernel))
    ShortWeights.finish (by decide) (by norm_num)
  have unit := SourceDensity.unit g (fun S hs h => by have := over504 S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have gate := (ShortProfile.early lo hi g (m:=1) (z:=0) (p:=0) (u3:=0) (.inl rfl) (.inl rfl)
    (.inl ⟨rfl,rfl⟩) lim pc).2.2.2 lt smallL tight (.inl room) (.inl wide) 0 (.inl rfl)
  exact ⟨by simpa [FocalExterior.extra,empty s1,smallC] using gate,unit,over579⟩

#print axioms actual
end
end JSP233.ShortAxes
