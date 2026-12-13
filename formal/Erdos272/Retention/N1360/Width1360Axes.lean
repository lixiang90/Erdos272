module

public import Erdos272.Retention.N1360.Width1360Basic
public import Erdos272.Retention.N1360.Width1360Profile
public import Erdos272.Retention.N1360.Width1360Density
public import Erdos272.Counting.N1360.Width1360Kernel

@[expose] public section
namespace JSP233.Width1360Axes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤1360*a*t ∧ 0≤1360*a*t^2-b*t-r ∧ d<1360*(1360*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 1360≤n) (hu : 0≤u)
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

theorem project {n l w r x y : ℝ} (lo : 1360≤n) (hl : 0≤l) (hw : 0≤w)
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
    (lo : 1360 ≤ N) (hi : N < 1420) (g : Start N c L R F P T) :
    (Width1360Profile.Gates N c L R (688/100) (-6-87/100+4-688/100) (Omitted N c F).card 0 ∧
      Width1360Profile.Gates N c L R (688/100) (-6-87/100+4-688/100) (Omitted N c F).card 1) ∧
    200*(Omitted N c F).card≤187*N ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 600*N < 1000*S.card := by
  have nlo : (1360:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(26/5)*Width N L R+882 := by
    have raw := Width1360Basic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have om := Width1360Avoiders.actual_omitted (by omega : 1360≤N) (by omega : N<2^11)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(39/5)*N := by
    have t : 5*((Omitted N c F).card:ℝ)≤39*N := by
      unfold Omitted
      exact_mod_cast (show 5*(TerminalDeficit51.OmittedAvoiders N 12 F (c:ℤ)).card≤39*N by omega)
    linarith only [t]
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg L) hw (cost (207/5) (39/5) c11 init)
    (69/100) (116/100) (by norm_num [Check,Test])
  have size2 : 100*L<69*N := by exact_mod_cast (show 100*(L:ℝ)<69*N by linarith only [broad.1])
  have lim : L≤1120 := by omega
  have pc := Width1360Profile.harmonic lim
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => Width1360Root.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have early := (Width1360Profile.early lo hi g (p:=0) (.inl rfl) (z:=85758209/153679680)
    (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 lim pc)
  have seed := early.1 (by norm_num) le_rfl
  have mid := project nlo (Nat.cast_nonneg L) hw (r:=1786/100) (x:=3042/100) (y:=0) (by
    have width := broad.2
    norm_num [FocalExterior.extra,Width] at seed width ⊢
    linarith only [seed,width,init,nlo]) (560/1000) (94/100) (by norm_num [Check,Test])
  have lt : L<R := by
    unfold Width at mid
    exact_mod_cast (show (L:ℝ)<R by linarith only [mid.2,nlo])
  have slim : 1000*L<560*N := by exact_mod_cast (show 1000*(L:ℝ)<560*N by linarith only [mid.1])
  have smallL : L≤810 := by omega
  have gate := early.2 lt smallL slim
  have fine := project nlo (Nat.cast_nonneg L) hw (r:=1559/100) (x:=2442/100) (y:=103/100) (by
    have lc : 0≤(L:ℝ)-c := sub_nonneg.mpr (by exact_mod_cast g.root_left.le)
    have nr : 0≤(N:ℝ)-R := sub_nonneg.mpr (by exact_mod_cast g.right_ground)
    norm_num [Width1360Square.Gate,ExclusiveSquare.rebate,FocalExterior.extra,Width] at gate ⊢
    linarith only [gate,init,mul_nonneg lc nr,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) lc,Nat.cast_nonneg (α:=ℝ) c])
    (54/100) (86/100) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤86*N/100 := by
    unfold Width at fine
    linarith only [fine.2]
  have bound : 100*L<54*N := by exact_mod_cast (show 100*(L:ℝ)<54*N by linarith only [fine.1])
  have over144 := Width1360Density.raise (m:=11) (z:=85758209/153679680) (t:=144) (h:=492) (e:=87/10)
    lo hi g lt smallL bound (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl ⟨by decide,_,ExclusiveExterior.start,_,_,_,_,Width1360Square.start⟩)
    (by decide) (by norm_num) (by norm_num)
  have s6 := CoverDensity.step (m:=6) g (fun S hs h => by have := over144 S hs h; omega)
  have over201 := Width1360Density.raise (m:=6) (z:=61/144+1/25+1/36) (t:=201) (h:=422) (e:=41/5)
    lo hi g lt smallL bound (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))) s6 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl ⟨by decide,_,FocalExterior.six,_,_,_,_,Width1360Square.six⟩)
    (by decide) (by norm_num) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := over201 S hs h; omega)
  have over255 := Width1360Density.raise (m:=4) (z:=61/144) (t:=255) (h:=353) (e:=79/10)
    lo hi g lt smallL bound (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl ⟨by decide,_,FocalExterior.four,_,_,_,_,Width1360Square.four⟩)
    (by decide) (by norm_num) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := over255 S hs h; omega)
  have over335 := Width1360Density.raise (m:=3) (z:=13/36) (t:=335) (h:=293) (e:=39/5)
    lo hi g lt smallL bound (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [FocalExterior.extra] using init)
    (.inl ⟨by decide,_,FocalExterior.short (by decide),_,_,_,_,Width1360Square.three⟩)
    (by decide) (by norm_num) (by norm_num)
  have omit335 := Width1360Avoiders.fewer (v:=109/20) (t:=335) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over335 S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := over335 S hs h; omega)
  have over460 := Width1360Density.raise (m:=2) (z:=1/4) (t:=460) (h:=190) (e:=109/20)
    lo hi g lt smallL bound (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit335)
    (.inl ⟨by decide,_,FocalExterior.short (by decide),_,_,_,_,Width1360Square.two⟩)
    (by decide) (by norm_num) (by norm_num)
  have omit460 := Width1360Avoiders.fewer (v:=74/25) (t:=460) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over460 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over501 := Width1360Density.raise (m:=2) (z:=1/4) (t:=501) (h:=158) (e:=74/25)
    lo hi g lt smallL bound (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit460)
    (.inl ⟨by decide,_,FocalExterior.short (by decide),_,_,_,_,Width1360Square.again⟩)
    (by decide) (by norm_num) (by norm_num)
  have omit501 := Width1360Avoiders.fewer (v:=247/100) (t:=501) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over501 S (sub hs) (Finset.mem_filter.mp hs).2)
  have unit := SourceDensity.unit g (fun S hs h => by have := over501 S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have over574 := Width1360Density.raise (m:=1) (z:=0) (t:=574) (h:=116) (e:=247/100)
    lo hi g lt smallL bound (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit501)
    (.inr ⟨_,_,Width1360Square.unit⟩)
    (by decide) (by norm_num) (by norm_num)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have coarseCount := Width1360Window.initial_count (k:=(11*N+19)/20) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := over574 S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have omit574 : ((Omitted N c F).card:ℝ)≤N := by exact_mod_cast (show (Omitted N c F).card≤N by omega)
  have density := Width1360Density.raise (m:=1) (z:=0) (t:=600) (h:=101) (e:=1)
    lo hi g lt smallL bound (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit574)
    (.inr ⟨_,_,Width1360Square.last⟩)
    (by decide) (by norm_num) (by norm_num)
  have count := Width1360Window.dense_crooked (k:=(11*N+19)/20) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := density S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have e : 200*((Omitted N c F).card:ℝ)≤187*N := by
    exact_mod_cast (show 200*(Omitted N c F).card≤187*N by omega)
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have cross := mul_le_mul_of_nonneg_right cl
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground : (R:ℝ)≤N))
  have mem := (mem_ground N _).mp g.root_mem
  have cpos : 1≤c := by omega
  have fee : Width1360Prepare.fee L c≤420 := by unfold Width1360Prepare.fee; split <;> norm_num
  have tight : 1000*L<356*N := by
    by_cases big : 320≤L
    · have coarse := (Width1360Profile.profile lo hi g lt unit (u:=0) (by rw [mul_zero]; exact Nat.cast_nonneg _) (by norm_num) pc (PairedMiddle.broad cpos g.root_left.le lim pc) (.inl rfl)).1
      have move := mul_le_mul_of_nonneg_right (show (320:ℝ)≤L by exact_mod_cast big)
        (sub_nonneg.mpr cl)
      have lc := project nlo (Nat.cast_nonneg L) hw (x:=158/10) (y:=-1) (r:=873/100) (by
        dsimp only [Width1360Profile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
          Width] at coarse ⊢
        linarith only [coarse,cross,e,move,cl,fee,Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) c])
        (356/1000) (61/100) (by norm_num [Check,Test])
      have lt : 1000*L<356*N := by exact_mod_cast (show 1000*(L:ℝ)<356*N by linarith only [lc.1])
      omega
    · omega
  have hH := Width1360Profile.narrow (L:=L) (by omega)
  have budget := CosetError.tight cpos g.root_left.le (by omega) (by linarith only [hH])
  have lowRoom : 1024*(85/100:ℝ)≤((N-c+1:ℕ):ℝ) := by
    have h : (871:ℝ)≤((N-c+1:ℕ):ℝ) := by
      exact_mod_cast (show 871≤N-c+1 by have := g.root_left; omega)
    linarith only [h]
  -- The first projection makes the tighter middle budget available. Use it
  -- once more to supply the full 900 points required by the exterior bound.
  have far : 900≤N-c := by
    have := g.root_left
    by_cases big : 356≤L
    · have gate := (Width1360Profile.profile lo hi g lt unit lowRoom (by norm_num) hH budget (.inl rfl)).1
      have move := mul_le_mul_of_nonneg_right (show (356:ℝ)≤L by exact_mod_cast big) (sub_nonneg.mpr cl)
      have lc := project nlo (Nat.cast_nonneg L) hw (x:=1245/100) (y:=-1) (r:=873/100) (by
        dsimp only [Width1360Profile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
          Width] at gate ⊢
        linarith only [gate,cross,e,move,cl,fee,Nat.cast_nonneg (α:=ℝ) N])
        (338/1000) (57/100) (by norm_num [Check,Test])
      have t : 1000*L<338*N := by exact_mod_cast (show 1000*(L:ℝ)<338*N by linarith only [lc.1])
      omega
    · omega
  have room : 1024*(87/100:ℝ)≤((N-c+1:ℕ):ℝ) := by
    have h : (900:ℝ)≤((N-c+1:ℕ):ℝ) := by exact_mod_cast (show 900≤N-c+1 by omega)
    linarith only [h]
  have gates := Width1360Profile.profile lo hi g lt unit room (by norm_num) hH budget (d:=4) (.inr ⟨rfl,far⟩)
  exact ⟨gates,by omega,unit,density⟩

#print axioms actual
end
end JSP233.Width1360Axes
