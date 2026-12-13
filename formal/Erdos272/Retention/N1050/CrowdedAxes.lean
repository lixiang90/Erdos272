module

public import Erdos272.Retention.N1050.CrowdedBasic
public import Erdos272.Retention.N1050.CrowdedProfile
public import Erdos272.Retention.N1050.CrowdedDensity
public import Erdos272.Counting.N1050.CrowdedKernel

@[expose] public section
namespace JSP233.CrowdedAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤1050*a*t ∧ 0≤1050*a*t^2-b*t-r ∧ d<1050*(1050*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 1050≤n) (hu : 0≤u)
    (p : a*u^2≤b*u+r*n+d) (ok : Test a b r d t) : u<t*n := by
  obtain ⟨ha,ht,slope,pos,limit⟩ := ok
  have hn : 0≤n := by linarith only [lo]
  have rate : 0≤a*(u+t*n)-b := by
    nlinarith only [slope,mul_nonneg ha hu,mul_le_mul_of_nonneg_right lo (mul_nonneg ha ht)]
  by_contra! h
  have q := mul_nonneg (sub_nonneg.mpr h) rate
  have v := mul_nonneg (sub_nonneg.mpr lo) (mul_nonneg (mul_nonneg ha (sq_nonneg t)) hn)
  nlinarith only [q,v,mul_nonneg (sub_nonneg.mpr lo) pos,limit,p]

def Check (d r x y a b : ℝ) : Prop :=
  Test (3359/40000) (x+(329/200)*y) r (d+y^2/2) a ∧
  Test (2921/100000) (y+(329/200)*x/(114959/40000)) r (d+x^2/(114959/20000)) b

theorem project {n l w d r x y : ℝ} (lo : 1050≤n) (hl : 0≤l) (hw : 0≤w)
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
    (lo : 1050 ≤ N) (hi : N < 1095) (g : Start N c L R F P T) :
    CrowdedProfile.Gates N c L R (653/100) (-1-66/100+360/100-653/100-265/100) (Omitted N c F).card ∧
    200*(Omitted N c F).card≤189*N ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 607*N < 1000*S.card := by
  have nlo : (1050:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(26/5)*Width N L R+882 := by
    have raw := CrowdedBasic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have om := CrowdedAvoiders.actual_omitted (by omega : 1050≤N) (by omega : N<1095)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(793/100)*N := by
    have v : 100*((Omitted N c F).card:ℝ)≤793*N := by
      unfold Omitted
      exact_mod_cast om
    linarith only [v]
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg L) hw (cost (207/5) (793/100) c11 init)
    (84/100) (142/100) (by norm_num [Check,Test])
  have size2 : 100*L<84*N := by exact_mod_cast (show 100*(L:ℝ)<84*N by linarith only [broad.1])
  have lim : L≤1095 := by omega
  have pc := CrowdedProfile.harmonic lim
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => CrowdedRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have early := (CrowdedProfile.early lo hi g (p:=0) (.inl rfl) (z:=85758209/153679680)
    (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 lim pc)
  have seed := early.1 (by norm_num) le_rfl
  have mid := project nlo (Nat.cast_nonneg L) hw (d:=882) (r:=1832/100) (x:=3042/100) (y:=0) (by
    have width := broad.2
    norm_num [FocalExterior.extra,Width] at seed width ⊢
    linarith only [seed,width,init,nlo]) (68/100) (114/100) (by norm_num [Check,Test])
  have slim : 100*L<68*N := by exact_mod_cast (show 100*(L:ℝ)<68*N by linarith only [mid.1])
  have smallL : L≤790 := by omega
  have gate := early.2.1 smallL (by norm_num) (by norm_num [ExclusiveSquare.rebate])
  have fine := project nlo (Nat.cast_nonneg L) hw (d:=476) (r:=1644/100) (x:=1210/100) (y:=103/100) (by
    norm_num [FocalExterior.extra,Width] at gate ⊢
    linarith only [gate,init]) (524/1000) (886/1000) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤886*N/1000 := by
    unfold Width at fine
    linarith only [fine.2]
  have wide : 110≤R-c-1 := by
    have d : 1000*(L+(N:ℝ))≤886*N+1000*R := by linarith only [w]
    have t : 1000*(L+N)≤886*N+1000*R := by exact_mod_cast d
    have := g.root_left
    omega
  have lt : L<R := by exact_mod_cast (show (L:ℝ)<R by linarith only [w,nlo])
  have bound : 1000*L<524*N := by exact_mod_cast (show 1000*(L:ℝ)<524*N by linarith only [fine.1])
  have over144 := CrowdedDensity.raise (m:=11) (z:=85758209/153679680) (t:=144) (h:=3804/10) (e:=886/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),_,_,_,_,CrowdedSquare.start⟩)
    (by decide) (by norm_num)
  have s6 := CoverDensity.step (m:=6) g (fun S hs h => by have := over144 S hs h; omega)
  have over201 := CrowdedDensity.raise (m:=6) (z:=61/144+1/25+1/36) (t:=201) (h:=325) (e:=836/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))) s6 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),_,_,_,_,CrowdedSquare.six⟩)
    (by decide) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := over201 S hs h; omega)
  have over255 := CrowdedDensity.raise (m:=4) (z:=61/144) (t:=255) (h:=280) (e:=803/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl ⟨by decide,_,.inl Dual1310Window.four,_,_,_,_,CrowdedSquare.four⟩)
    (by decide) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := over255 S hs h; omega)
  have over335 := CrowdedDensity.raise (m:=3) (z:=13/36) (t:=335) (h:=227) (e:=794/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simp [FocalExterior.extra]; linarith only [init,nlo])
    (.inl ⟨by decide,_,.inl (Dual1310Window.three (by decide)),_,_,_,_,CrowdedSquare.three⟩)
    (by decide) (by norm_num)
  have omit335 := CrowdedAvoiders.fewer (v:=520/100) (t:=335) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over335 S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := over335 S hs h; omega)
  have over464 := CrowdedDensity.raise (m:=2) (z:=1/4) (t:=464) (h:=146) (e:=520/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit335)
    (.inl ⟨by decide,_,.inl (Dual1310Window.three (by decide)),_,_,_,_,CrowdedSquare.two⟩)
    (by decide) (by norm_num)
  have omit464 := CrowdedAvoiders.fewer (v:=272/100) (t:=464) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over464 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over517 := CrowdedDensity.raise (m:=2) (z:=1/4) (t:=517) (h:=117) (e:=272/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit464)
    (.inl ⟨by decide,_,.inl (Dual1310Window.three (by decide)),_,_,_,_,CrowdedSquare.again⟩)
    (by decide) (by norm_num)
  have omit517 := CrowdedAvoiders.fewer (v:=220/100) (t:=517) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over517 S (sub hs) (Finset.mem_filter.mp hs).2)
  have unit := SourceDensity.unit g (fun S hs h => by have := over517 S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have over593 := CrowdedDensity.raise (m:=1) (z:=0) (t:=593) (h:=83) (e:=220/100)
    lo hi g lt smallL bound wide (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit517)
    (.inr ⟨_,_,CrowdedSquare.unit⟩)
    (by decide) (by norm_num)
  have omit593 := CrowdedAvoiders.fewer (v:=166/100) (t:=593) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over593 S (sub hs) (Finset.mem_filter.mp hs).2)
  have density := CrowdedDensity.raise (m:=1) (z:=0) (t:=607) (h:=772/10) (e:=166/100)
    lo hi g lt smallL bound wide (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit593)
    (.inr ⟨_,_,CrowdedSquare.last⟩)
    (by decide) (by norm_num)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have count := CrowdedWindow.dense_crooked (k:=(109*N+199)/200) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := density S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have e : 200*((Omitted N c F).card:ℝ)≤189*N := by
    exact_mod_cast (show 200*(Omitted N c F).card≤189*N by omega)
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have cross := mul_le_mul_of_nonneg_right cl
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground : (R:ℝ)≤N))
  have cut {k u x a : ℝ} (coef : Harmonic L≤k) (room : 1024*u≤((N-c+1:ℕ):ℝ))
      (cap : u≤1) (payment : 1231/100-k+1+u+225/100≤14)
      (slope : 1023/100+k-(1231/100-k+1+u+225/100)≤x)
      (al : 1/4≤a) (test : Check 84 (1571/200) x (-1/2) a (6/10)) : (L:ℝ)<a*N := by
    by_cases big : 210≤L
    · have coarse := CrowdedProfile.profile lo hi g lt unit room cap coef smallL
        (CrowdedMoment.early (by have := g.root_left;omega)) (.inl rfl)
      have move := mul_le_mul_of_nonneg_right (show (210:ℝ)≤L by exact_mod_cast big)
        (sub_nonneg.mpr cl)
      refine (project nlo (Nat.cast_nonneg L) hw ?_ _ _ test).1
      dsimp only [CrowdedProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
          Width] at coarse ⊢
      linarith only [coarse,cross,e,move,cl,mul_le_mul_of_nonneg_right payment (sub_nonneg.mpr cl),
        mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg (α:=ℝ) L),Nat.cast_nonneg (α:=ℝ) N]
    · linarith only [mul_le_mul_of_nonneg_right al (Nat.cast_nonneg (α:=ℝ) N),nlo,
        show (L:ℝ)<210 by exact_mod_cast lt_of_not_ge big]
  have a := cut (a:=36/100) (x:=920/100) (u:=0) (CrowdedProfile.medium smallL)
    (by rw [mul_zero]; exact Nat.cast_nonneg _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Check,Test])
  have tight : 100*L<36*N := by exact_mod_cast (show 100*(L:ℝ)<36*N by linarith only [a])
  have finalH := Dual1310Harmonic.bound 420 6620 (show L≤420 by omega) (by decide +kernel)
  have hf : Harmonic L≤662/100 := by linarith only [finalH]
  have room0 : 1024*(65/100:ℝ)≤((N-c+1:ℕ):ℝ) := by
    have h : (666:ℝ)≤((N-c+1:ℕ):ℝ) := by exact_mod_cast (show 666≤N-c+1 by have := g.root_left; omega)
    linarith only [h]
  have b := cut (a:=34/100) (x:=726/100) hf room0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Check,Test])
  have narrow : 100*L<34*N := by exact_mod_cast (show 100*(L:ℝ)<34*N by linarith only [b])
  have room : 1024*(66/100:ℝ)≤((N-c+1:ℕ):ℝ) := by
    have h : (680:ℝ)≤((N-c+1:ℕ):ℝ) := by exact_mod_cast (show 680≤N-c+1 by have := g.root_left; omega)
    linarith only [h]
  have hl := Dual1310Harmonic.bound 372 6530 (show L≤372 by omega) (by decide +kernel)
  have hf' : Harmonic L≤653/100 := by linarith only [hl]
  have gates := CrowdedProfile.profile lo hi g lt unit room (by norm_num) hf' smallL (d:=360/100)
    (CrowdedMoment.late (by have := g.root_left; omega))
    (.inr ⟨rfl,by have := g.root_left;omega⟩)
  exact ⟨gates,by omega,unit,density⟩

#print axioms actual
end
end JSP233.CrowdedAxes
