module

public import Erdos272.Retention.N1500.MinimumBasic
public import Erdos272.Retention.N1500.MinimumProfile
public import Erdos272.Retention.N1500.MinimumDensity
public import Erdos272.Counting.N1500.MinimumKernel

@[expose] public section
namespace JSP233.MinimumAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤1500*a*t ∧ 0≤1500*a*t^2-b*t-r ∧ d<1500*(1500*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 1500≤n) (hu : 0≤u)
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

theorem project {n l w r x y : ℝ} (lo : 1500≤n) (hl : 0≤l) (hw : 0≤w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2≤r*n+x*l+y*w+882)
    (a b : ℝ) (ok : Check r x y a b) : l<a*n ∧ w<b*n := by
  constructor
  · apply below lo hl _ ok.1
    nlinarith only [p,sq_nonneg (w-(329/200)*l-y)]
  · apply below lo hw _ ok.2
    nlinarith only [p,sq_nonneg ((114959/40000)*l-(329/200)*w-x),sq_nonneg w]

open HarmonicAbel29

set_option maxHeartbeats 3200000 in
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 1500 ≤ N) (hi : N < 1600) (g : Start N c L R F P T) :
    (MinimumProfile.Gates N c L R (697/100) (-6-45/100+4-697/100) (Omitted N c F).card 0 ∧
      MinimumProfile.Gates N c L R (697/100) (-6-45/100+4-697/100) (Omitted N c F).card 1) ∧
    200*(Omitted N c F).card≤187*N ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 596*N < 1000*S.card := by
  have nlo : (1500:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(26/5)*Width N L R+882 := by
    have raw := MinimumBasic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have om := MinimumAvoiders.actual_omitted (by omega : 1500≤N) (by omega : N<2^11)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(43/5)*N := by
    have t : 5*((Omitted N c F).card:ℝ)≤43*N := by
      unfold Omitted
      exact_mod_cast (show 5*(TerminalDeficit51.OmittedAvoiders N 12 F (c:ℤ)).card≤43*N by omega)
    linarith only [t]
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg L) hw (cost (207/5) (43/5) c11 init)
    (65/100) (110/100) (by norm_num [Check,Test])
  have size2 : 100*L<65*N := by exact_mod_cast (show 100*(L:ℝ)<65*N by linarith only [broad.1])
  have lim : L≤1120 := by omega
  have pc := MinimumProfile.harmonic lim
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => MinimumRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have seed := (MinimumProfile.early lo hi g (p:=0) (.inl rfl) (z:=85758209/153679680)
    (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 lim pc).1 (by norm_num) le_rfl
  have mid := project nlo (Nat.cast_nonneg L) hw (r:=1869/100) (x:=771/25) (y:=0) (by
    have width := broad.2
    norm_num [FocalExterior.extra,Width] at seed width ⊢
    linarith only [seed,width,init,nlo]) (54/100) (90/100) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤90*N/100 := by
    unfold Width at mid
    linarith only [mid.2]
  have lt : L<R := by
    have upper : (L:ℝ)<R := by linarith only [w,nlo]
    exact_mod_cast upper
  have bound : 100*L<54*N := by exact_mod_cast (show 100*(L:ℝ)<54*N by linarith only [mid.1])
  have smallL : L≤867 := by omega
  have over144 := MinimumDensity.raise (m:=11) (z:=85758209/153679680) (t:=144) (h:=543) (e:=191/20)
    lo hi g lt smallL (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl ⟨by decide,_,ExclusiveExterior.start,_,_,_,_,MinimumSquare.start⟩)
    (by decide) (by norm_num) (by norm_num)
  have s6 := CoverDensity.step (m:=6) g (fun S hs h => by have := over144 S hs h; omega)
  have over201 := MinimumDensity.raise (m:=6) (z:=61/144+1/25+1/36) (t:=201) (h:=470) (e:=451/50)
    lo hi g lt smallL (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))) s6 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl ⟨by decide,_,FocalExterior.six,_,_,_,_,MinimumSquare.six⟩)
    (by decide) (by norm_num) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := over201 S hs h; omega)
  have over255 := MinimumDensity.raise (m:=4) (z:=61/144) (t:=255) (h:=400) (e:=87/10)
    lo hi g lt smallL (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl ⟨by decide,_,FocalExterior.four,_,_,_,_,MinimumSquare.four⟩)
    (by decide) (by norm_num) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := over255 S hs h; omega)
  have over335 := MinimumDensity.raise (m:=3) (z:=13/36) (t:=335) (h:=325) (e:=43/5)
    lo hi g lt smallL (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [FocalExterior.extra] using init)
    (.inl ⟨by decide,_,FocalExterior.short (by decide),_,_,_,_,MinimumSquare.three⟩)
    (by decide) (by norm_num) (by norm_num)
  have omit335 := MinimumAvoiders.fewer (v:=119/20) (t:=335) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over335 S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := over335 S hs h; omega)
  have over460 := MinimumDensity.raise (m:=2) (z:=1/4) (t:=460) (h:=212) (e:=119/20)
    lo hi g lt smallL (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit335)
    (.inl ⟨by decide,_,FocalExterior.short (by decide),_,_,_,_,MinimumSquare.two⟩)
    (by decide) (by norm_num) (by norm_num)
  have omit460 := MinimumAvoiders.fewer (v:=16/5) (t:=460) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over460 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over501 := MinimumDensity.raise (m:=2) (z:=1/4) (t:=501) (h:=180) (e:=16/5)
    lo hi g lt smallL (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit460)
    (.inl ⟨by decide,_,FocalExterior.short (by decide),_,_,_,_,MinimumSquare.again⟩)
    (by decide) (by norm_num) (by norm_num)
  have omit501 := MinimumAvoiders.fewer (v:=133/50) (t:=501) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over501 S (sub hs) (Finset.mem_filter.mp hs).2)
  have unit := SourceDensity.unit g (fun S hs h => by have := over501 S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have over574 := MinimumDensity.raise (m:=1) (z:=0) (t:=574) (h:=259/2) (e:=133/50)
    lo hi g lt smallL (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit501)
    (.inr ⟨_,_,MinimumSquare.unit⟩)
    (by decide) (by norm_num) (by norm_num)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have coarseCount := MinimumWindow.initial_count (k:=(11*N+19)/20) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := over574 S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have omit574 : ((Omitted N c F).card:ℝ)≤N := by exact_mod_cast (show (Omitted N c F).card≤N by omega)
  have density := MinimumDensity.raise (m:=1) (z:=0) (t:=596) (h:=116) (e:=1)
    lo hi g lt smallL (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit574)
    (.inr ⟨_,_,MinimumSquare.last⟩)
    (by decide) (by norm_num) (by norm_num)
  have count := MinimumWindow.dense_crooked (k:=(11*N+19)/20) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := density S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have e : 200*((Omitted N c F).card:ℝ)≤187*N := by
    exact_mod_cast (show 200*(Omitted N c F).card≤187*N by omega)
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have cross := mul_le_mul_of_nonneg_right cl
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground : (R:ℝ)≤N))
  have mem := (mem_ground N _).mp g.root_mem
  have cpos : 1≤c := by omega
  have fee : MinimumPrepare.fee L c≤420 := by unfold MinimumPrepare.fee; split <;> norm_num
  have tight : L≤575 := by
    by_cases big : 320≤L
    · have coarse := (MinimumProfile.profile lo hi g lt unit (u:=0) (by rw [mul_zero]; exact Nat.cast_nonneg _) (by norm_num) pc (PairedMiddle.broad cpos g.root_left.le lim pc) (.inl rfl)).1
      have move := mul_le_mul_of_nonneg_right (show (320:ℝ)≤L by exact_mod_cast big)
        (sub_nonneg.mpr cl)
      have lc := project nlo (Nat.cast_nonneg L) hw (x:=161/10) (y:=-1) (r:=983/100) (by
        dsimp only [MinimumProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
          Width] at coarse ⊢
        linarith only [coarse,cross,e,move,cl,fee,Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) c])
        (352/1000) (60/100) (by norm_num [Check,Test])
      have lt : 1000*L<352*N := by exact_mod_cast (show 1000*(L:ℝ)<352*N by linarith only [lc.1])
      omega
    · omega
  have hH := MinimumProfile.narrow (L:=L) (by omega)
  have room : 2048*(45/100:ℝ)≤((N-c+1:ℕ):ℝ) := by
    have h : (922:ℝ)≤((N-c+1:ℕ):ℝ) := by
      exact_mod_cast (show 922≤N-c+1 by have := g.root_left; omega)
    linarith only [h]
  have gates := MinimumProfile.profile lo hi g lt unit room (by norm_num) hH
    (CosetError.tight cpos g.root_left.le (by omega) (by linarith only [hH])) (d:=4) (.inr ⟨rfl,by have := g.root_left; omega⟩)
  exact ⟨gates,by omega,unit,density⟩

#print axioms actual
end
end JSP233.MinimumAxes
