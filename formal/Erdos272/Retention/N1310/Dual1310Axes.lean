module

public import Erdos272.Retention.N1310.Dual1310Basic
public import Erdos272.Retention.N1310.Dual1310Profile
public import Erdos272.Retention.N1310.Dual1310Density
public import Erdos272.Counting.N1310.Dual1310Kernel

@[expose] public section
namespace JSP233.Dual1310Axes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤1310*a*t ∧ 0≤1310*a*t^2-b*t-r ∧ d<1310*(1310*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 1310≤n) (hu : 0≤u)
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

theorem project {n l w r x y : ℝ} (lo : 1310≤n) (hl : 0≤l) (hw : 0≤w)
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
    (lo : 1310 ≤ N) (hi : N < 1360) (g : Start N c L R F P T) :
    (Dual1310Profile.Gates N c L R (671/100) (-6-84/100+383/100-671/100) (Omitted N c F).card 0 ∧
      Dual1310Profile.Gates N c L R (671/100) (-6-84/100+383/100-671/100) (Omitted N c F).card 1) ∧
    200*(Omitted N c F).card≤187*N ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 600*N < 1000*S.card := by
  have nlo : (1310:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(26/5)*Width N L R+882 := by
    have raw := Dual1310Basic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have om := Dual1310Avoiders.actual_omitted (by omega : 1310≤N) (by omega : N<2^11)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤8*N := by
    unfold Omitted
    exact_mod_cast om
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg L) hw (cost (207/5) 8 c11 init)
    (71/100) (120/100) (by norm_num [Check,Test])
  have size2 : 100*L<71*N := by exact_mod_cast (show 100*(L:ℝ)<71*N by linarith only [broad.1])
  have lim : L≤1120 := by omega
  have pc := Dual1310Profile.harmonic lim
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => Dual1310Root.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have early := (Dual1310Profile.early lo hi g (p:=0) (.inl rfl) (z:=85758209/153679680)
    (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 lim pc)
  have seed := early.1 (by norm_num) le_rfl
  have mid := project nlo (Nat.cast_nonneg L) hw (r:=181/10) (x:=3042/100) (y:=0) (by
    have width := broad.2
    norm_num [FocalExterior.extra,Width] at seed width ⊢
    linarith only [seed,width,init,nlo]) (580/1000) (97/100) (by norm_num [Check,Test])
  have lt : L<R := by
    unfold Width at mid
    exact_mod_cast (show (L:ℝ)<R by linarith only [mid.2,nlo])
  have slim : 1000*L<580*N := by exact_mod_cast (show 1000*(L:ℝ)<580*N by linarith only [mid.1])
  have smallL : L≤790 := by omega
  have gate := early.2 lt smallL slim
  have fine := project nlo (Nat.cast_nonneg L) hw (r:=1569/100) (x:=2434/100) (y:=103/100) (by
    have lc : 0≤(L:ℝ)-c := sub_nonneg.mpr (by exact_mod_cast g.root_left.le)
    have nr : 0≤(N:ℝ)-R := sub_nonneg.mpr (by exact_mod_cast g.right_ground)
    norm_num [Dual1310Square.Gate,Dual1310Window.loss,ExclusiveSquare.rebate,FocalExterior.extra,Width] at gate ⊢
    linarith only [gate,init,mul_nonneg lc nr,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) lc,Nat.cast_nonneg (α:=ℝ) c])
    (54/100) (89/100) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤89*N/100 := by
    unfold Width at fine
    linarith only [fine.2]
  have bound : 100*L<54*N := by exact_mod_cast (show 100*(L:ℝ)<54*N by linarith only [fine.1])
  have over144 := Dual1310Density.raise (m:=11) (z:=85758209/153679680) (t:=144) (h:=473) (e:=893/100)
    lo hi g lt smallL bound (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl ⟨by decide,_,Dual1310Window.eleven,_,_,_,_,Dual1310Square.start⟩)
    (by decide) (by norm_num) (by norm_num)
  have s6 := CoverDensity.step (m:=6) g (fun S hs h => by have := over144 S hs h; omega)
  have over201 := Dual1310Density.raise (m:=6) (z:=61/144+1/25+1/36) (t:=201) (h:=406) (e:=841/100)
    lo hi g lt smallL bound (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))) s6 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl ⟨by decide,_,Dual1310Window.six,_,_,_,_,Dual1310Square.six⟩)
    (by decide) (by norm_num) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := over201 S hs h; omega)
  have over255 := Dual1310Density.raise (m:=4) (z:=61/144) (t:=255) (h:=341) (e:=808/100)
    lo hi g lt smallL bound (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl ⟨by decide,_,Dual1310Window.four,_,_,_,_,Dual1310Square.four⟩)
    (by decide) (by norm_num) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := over255 S hs h; omega)
  have over335 := Dual1310Density.raise (m:=3) (z:=13/36) (t:=335) (h:=283) (e:=8)
    lo hi g lt smallL bound (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [FocalExterior.extra] using init)
    (.inl ⟨by decide,_,Dual1310Window.three (by decide),_,_,_,_,Dual1310Square.three⟩)
    (by decide) (by norm_num) (by norm_num)
  have omit335 := Dual1310Avoiders.fewer (v:=535/100) (t:=335) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over335 S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := over335 S hs h; omega)
  have over460 := Dual1310Density.raise (m:=2) (z:=1/4) (t:=460) (h:=182) (e:=535/100)
    lo hi g lt smallL bound (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit335)
    (.inl ⟨by decide,_,Dual1310Window.three (by decide),_,_,_,_,Dual1310Square.two⟩)
    (by decide) (by norm_num) (by norm_num)
  have omit460 := Dual1310Avoiders.fewer (v:=282/100) (t:=460) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over460 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over501 := Dual1310Density.raise (m:=2) (z:=1/4) (t:=501) (h:=149) (e:=282/100)
    lo hi g lt smallL bound (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit460)
    (.inl ⟨by decide,_,Dual1310Window.three (by decide),_,_,_,_,Dual1310Square.again⟩)
    (by decide) (by norm_num) (by norm_num)
  have omit501 := Dual1310Avoiders.fewer (v:=238/100) (t:=501) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over501 S (sub hs) (Finset.mem_filter.mp hs).2)
  have unit := SourceDensity.unit g (fun S hs h => by have := over501 S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have over574 := Dual1310Density.raise (m:=1) (z:=0) (t:=574) (h:=112) (e:=238/100)
    lo hi g lt smallL bound (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit501)
    (.inr ⟨_,_,Dual1310Square.unit⟩)
    (by decide) (by norm_num) (by norm_num)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have coarseCount := Dual1310Window.initial_count (k:=(11*N+19)/20) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := over574 S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have omit574 : ((Omitted N c F).card:ℝ)≤N := by exact_mod_cast (show (Omitted N c F).card≤N by omega)
  have density := Dual1310Density.raise (m:=1) (z:=0) (t:=600) (h:=97) (e:=1)
    lo hi g lt smallL bound (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit574)
    (.inr ⟨_,_,Dual1310Square.last⟩)
    (by decide) (by norm_num) (by norm_num)
  have count := Dual1310Window.dense_crooked (k:=(11*N+19)/20) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := density S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have e : 200*((Omitted N c F).card:ℝ)≤187*N := by
    exact_mod_cast (show 200*(Omitted N c F).card≤187*N by omega)
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have cross := mul_le_mul_of_nonneg_right cl
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground : (R:ℝ)≤N))
  have mem := (mem_ground N _).mp g.root_mem
  have cpos : 1≤c := by omega
  have fee : Dual1310Prepare.fee L c≤420 := by unfold Dual1310Prepare.fee; split <;> norm_num
  have tight : 1000*L<364*N := by
    by_cases big : 320≤L
    · have coarse := (Dual1310Profile.profile lo hi g lt unit (u:=0) (by rw [mul_zero]; exact Nat.cast_nonneg _) (by norm_num) pc (PairedMiddle.broad cpos g.root_left.le lim pc) (.inl rfl)).1
      have move := mul_le_mul_of_nonneg_right (show (320:ℝ)≤L by exact_mod_cast big)
        (sub_nonneg.mpr cl)
      have lc := project nlo (Nat.cast_nonneg L) hw (x:=1584/100) (y:=-1) (r:=861/100) (by
        dsimp only [Dual1310Profile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
          Width] at coarse ⊢
        linarith only [coarse,cross,e,move,cl,fee,Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) c])
        (364/1000) (62/100) (by norm_num [Check,Test])
      have lt : 1000*L<364*N := by exact_mod_cast (show 1000*(L:ℝ)<364*N by linarith only [lc.1])
      omega
    · omega
  have hH := Dual1310Profile.narrow (L:=L) (by omega)
  have budget := CosetError.tight cpos g.root_left.le (by omega) (by linarith only [hH])
  have lowRoom : 1024*(81/100:ℝ)≤((N-c+1:ℕ):ℝ) := by
    have h : (830:ℝ)≤((N-c+1:ℕ):ℝ) := by
      exact_mod_cast (show 830≤N-c+1 by have := g.root_left; omega)
    linarith only [h]
  -- Reuse the exact divisor window once the first projection has supplied 800 points.
  have far : 1000*L<337*N := by
    have := g.root_left
    by_cases big : 440≤L
    · have gate := (Dual1310Profile.profile lo hi g lt unit lowRoom (by norm_num) hH budget
        (d:=383/100) (.inr ⟨rfl,by omega⟩)).1
      have move := mul_le_mul_of_nonneg_right (show (440:ℝ)≤L by exact_mod_cast big) (sub_nonneg.mpr cl)
      have lc := project nlo (Nat.cast_nonneg L) hw (x:=95/10) (y:=-1) (r:=861/100) (by
        dsimp only [Dual1310Profile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
          Width] at gate ⊢
        linarith only [gate,cross,e,move,cl,fee,Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) c])
        (337/1000) (57/100) (by norm_num [Check,Test])
      exact_mod_cast (show 1000*(L:ℝ)<337*N by linarith only [lc.1])
    · omega
  have room : 1024*(84/100:ℝ)≤((N-c+1:ℕ):ℝ) := by
    have h : (861:ℝ)≤((N-c+1:ℕ):ℝ) := by exact_mod_cast (show 861≤N-c+1 by have := g.root_left;omega)
    linarith only [h]
  have finalH := Dual1310Harmonic.bound 460 6710 (show L≤460 by omega) (by decide +kernel)
  have hf : Harmonic L≤671/100 := by linarith only [finalH]
  have gates := Dual1310Profile.profile lo hi g lt unit room (by norm_num) hf budget (d:=383/100)
    (.inr ⟨rfl,by have := g.root_left;omega⟩)
  exact ⟨gates,by omega,unit,density⟩

#print axioms actual
end
end JSP233.Dual1310Axes
