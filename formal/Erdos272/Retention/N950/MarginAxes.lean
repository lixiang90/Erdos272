module

public import Erdos272.Retention.N950.MarginProfile
public import Erdos272.Retention.N950.MarginDensity
public import Erdos272.Retention.N950.MarginAvoiders

@[expose] public section
namespace JSP233.MarginAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤950*a*t ∧ 0≤950*a*t^2-b*t-r ∧ d<950*(950*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 950≤n) (hu : 0≤u)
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

theorem project {n l w d r x y : ℝ} (lo : 950≤n) (hl : 0≤l) (hw : 0≤w)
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
    (lo : 950 ≤ N) (hi : N < 1000) (g : Start N c L R F P T) :
    MarginSquare.Gate N L ((N:ℝ)-R) c 0 0 (Omitted N c F).card ∧
    ((Omitted N c F).card:ℝ)≤181/100*N ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 572*N < 1000*S.card := by
  have nlo : (950:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have om := MarginAvoiders.actual_omitted (by omega : 950≤N) (by omega : N<1000)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(738/100)*N := by
    have v : 100*((Omitted N c F).card:ℝ)≤738*N := by
      unfold Omitted
      exact_mod_cast om
    linarith only [v]
  have lim : L≤1050 := (g.left_right.trans g.right_ground).trans (by omega)
  have pc := VisibleProfile.harmonic lim
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => MarginRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have early := (MarginProfile.early lo hi g (p:=0) (.inl rfl) (z:=85758209/153679680)
    (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 lim pc)
  have seed := early.1 (by norm_num) le_rfl
  have mid := project nlo (Nat.cast_nonneg L) hw (d:=485) (r:=1622/100) (x:=3042/100) (y:=103/100) (by
    norm_num [FocalExterior.extra,Width] at seed ⊢
    linarith only [seed,init]) (71/100) (119/100) (by norm_num [Check,Test])
  have slim : 100*L<71*N := by exact_mod_cast (show 100*(L:ℝ)<71*N by linarith only [mid.1])
  have smallL : L≤790 := by omega
  have gate := early.2.1 smallL (by norm_num) (by norm_num [ExclusiveSquare.rebate])
  have prelim := project nlo (Nat.cast_nonneg L) hw (d:=288) (r:=1575/100) (x:=1140/100) (y:=103/100) (by
    norm_num [FocalExterior.extra,Width] at gate ⊢
    linarith only [gate,init]) (539/1000) (910/1000) (by norm_num [Check,Test])
  have lt : L<R := by
    unfold Width at prelim
    exact_mod_cast (show (L:ℝ)<R by linarith only [prelim.2,nlo])
  have strict := early.2.2.1 smallL (by norm_num) (by norm_num [ExclusiveSquare.rebate]) lt
  have fine := project nlo (Nat.cast_nonneg L) hw (d:=288) (r:=1425/100) (x:=755/100) (y:=153/100) (by
    norm_num [FocalExterior.extra,Width] at strict ⊢
    linarith only [strict,init]) (495/1000) (838/1000) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤838*N/1000 := by
    unfold Width at fine
    linarith only [fine.2]
  have wide : 110≤R-c-1 := by
    have d : 1000*(L+(N:ℝ))≤838*N+1000*R := by linarith only [w]
    have t : 1000*(L+N)≤838*N+1000*R := by exact_mod_cast d
    have := g.root_left
    omega
  have bound : 1000*L<495*N := by exact_mod_cast (show 1000*(L:ℝ)<495*N by linarith only [fine.1])
  have over126 := MarginDensity.raise (m:=11) (z:=85758209/153679680) (y:=0/1000) (t:=126) (h:=35800/100) (e:=826/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (by norm_num)) (.inl ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),_,_,_,_,MarginSquare.start⟩)
    (by decide) (by norm_num)
  have s7 := CoverDensity.step (m:=7) g (fun S hs h => by have := over126 S hs h; omega)
  have over144 := MarginDensity.raise (m:=11) (z:=85758209/153679680) (y:=46/1000) (t:=144) (h:=34300/100) (e:=826/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inr ⟨rfl,rfl,s7⟩) (.inl ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),_,_,_,_,MarginSquare.seven⟩)
    (by decide) (by norm_num)
  have s6 := CoverDensity.step (m:=6) g (fun S hs h => by have := over144 S hs h; omega)
  have over201 := MarginDensity.raise (m:=6) (z:=61/144+1/25+1/36) (y:=0/1000) (t:=201) (h:=29800/100) (e:=777/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))) s6 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (by norm_num)) (.inl ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),_,_,_,_,MarginSquare.six⟩)
    (by decide) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := over201 S hs h; omega)
  have over255 := MarginDensity.raise (m:=4) (z:=61/144) (y:=0/1000) (t:=255) (h:=25900/100) (e:=746/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (by norm_num)) (.inl ⟨by decide,_,.inl Dual1310Window.four,_,_,_,_,MarginSquare.four⟩)
    (by decide) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := over255 S hs h; omega)
  have over318 := MarginDensity.raise (m:=3) (z:=13/36) (y:=0/1000) (t:=318) (h:=21600/100) (e:=738/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (by norm_num)) (.inl ⟨by decide,_,.inl (Dual1310Window.three (by decide)),_,_,_,_,MarginSquare.three⟩)
    (by decide) (by norm_num)
  have omit318 := MarginAvoiders.fewer (v:=579/100) (t:=318) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over318 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over335 := MarginDensity.raise (m:=3) (z:=13/36) (y:=0/1000) (t:=335) (h:=20200/100) (e:=579/100)
    lo hi g lt smallL bound wide (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [FocalExterior.extra] using omit318)
    (.inl (by norm_num)) (.inl ⟨by decide,_,.inl (Dual1310Window.three (by decide)),_,_,_,_,MarginSquare.again⟩)
    (by decide) (by norm_num)
  have omit335 := MarginAvoiders.fewer (v:=522/100) (t:=335) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over335 S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := over335 S hs h; omega)
  have over445 := MarginDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=445) (h:=14200/100) (e:=522/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit335)
    (.inl (by norm_num)) (.inl ⟨by decide,_,.inl (Dual1310Window.three (by decide)),_,_,_,_,MarginSquare.two⟩)
    (by decide) (by norm_num)
  have omit445 := MarginAvoiders.fewer (v:=296/100) (t:=445) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over445 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over501 := MarginDensity.raise (m:=2) (z:=1/4) (y:=0/1000) (t:=501) (h:=11460/100) (e:=296/100)
    lo hi g lt smallL bound wide (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit445)
    (.inl (by norm_num)) (.inl ⟨by decide,_,.inl (Dual1310Window.three (by decide)),_,_,_,_,MarginSquare.twice⟩)
    (by decide) (by norm_num)
  have omit501 := MarginAvoiders.fewer (v:=234/100) (t:=501) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over501 S (sub hs) (Finset.mem_filter.mp hs).2)
  have unit := SourceDensity.unit g (fun S hs h => by have := over501 S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have over572 := MarginDensity.raise (m:=1) (z:=0) (y:=0/1000) (t:=572) (h:=8300/100) (e:=234/100)
    lo hi g lt smallL bound wide (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit501)
    (.inl (by norm_num)) (.inr ⟨by norm_num,_,_,MarginSquare.unit⟩)
    (by decide) (by norm_num)
  have count := MarginAvoiders.fewer (v:=181/100) (t:=572) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over572 S (sub hs) (Finset.mem_filter.mp hs).2)
  have gate := (MarginProfile.early lo hi g (m:=1) (z:=0) (p:=0) (.inl rfl)
    (.inl ⟨rfl,rfl⟩) s1 lim pc).2.2.2 lt smallL bound wide
  exact ⟨by simpa [FocalExterior.extra] using gate,count,unit,over572⟩

#print axioms actual
end
end JSP233.MarginAxes
