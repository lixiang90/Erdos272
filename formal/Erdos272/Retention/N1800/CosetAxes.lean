module

public import Erdos272.Retention.N1800.CosetBasic
public import Erdos272.Retention.N1800.CosetProfile
public import Erdos272.Retention.N1800.CosetDensity
public import Erdos272.Counting.N1800.CosetKernel

@[expose] public section
namespace JSP233.CosetAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤1800*a*t ∧ 0≤1800*a*t^2-b*t-r ∧ d<1800*(1800*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 1800≤n) (hu : 0≤u)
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

theorem project {n l w r x y : ℝ} (lo : 1800≤n) (hl : 0≤l) (hw : 0≤w)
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
    (lo : 1800 ≤ N) (hi : N < 1900) (g : Start N c L R F P T) :
    CosetProfile.Gates N c L R (709/100) (-6-14/25) (Omitted N c F).card ∧
    1000*L≤320*N ∧ 3*L+2*(L+(N-R))≤2*N ∧
    200*(Omitted N c F).card≤183*N ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 600*N < 1000*S.card := by
  have nlo : (1800:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(26/5)*Width N L R+882 := by
    have raw := CosetBasic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have om := CosetAvoiders.actual_omitted (by omega : 1800≤N) (by omega : N<2^12)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(17/2)*N := by
    have t : 2*((Omitted N c F).card:ℝ)≤17*N := by
      unfold Omitted
      exact_mod_cast (show 2*(TerminalDeficit51.OmittedAvoiders N 12 F (c:ℤ)).card≤17*N by omega)
    linarith only [t]
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg L) hw (cost (207/5) (17/2) c11 init)
    (570/1000) (960/1000) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤960*N/1000 := by
    unfold Width at broad
    linarith only [broad.2]
  have size2 : 1000*L<570*N := by exact_mod_cast (show 1000*(L:ℝ)<570*N by linarith only [broad.1])
  have lim : L≤1120 := by omega
  have pc := CosetProfile.harmonic lim
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => CosetRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have large := CosetDensity.raise (m:=11) (z:=85758209/153679680) (t:=177) (h:=540+22+4*(19/2)) (e:=19/2)
    lo hi g lim pc (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))) s11 (by
      norm_num [CosetExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inr (.inr ⟨by decide,_,2363/100,ExclusiveExterior.start,by convert CosetSquare.start using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s5 := CoverDensity.step (m:=5) g (fun S hs h => by have := large S hs h; omega)
  have fifth := CosetDensity.raise (m:=5) (z:=61/144+1/25) (t:=275) (h:=398+22+5*(44/5)) (e:=44/5)
    lo hi g lim pc (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s5 (by
      norm_num [CosetExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (.inr ⟨by decide,_,94/5,CosetExterior.five,by convert CosetSquare.five using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := fifth S hs h; omega)
  have more := CosetDensity.raise (m:=3) (z:=13/36) (t:=366) (h:=287+22+5*(17/2)) (e:=17/2)
    lo hi g lim pc (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [CosetExterior.extra] using init)
    (.inl (.inr ⟨by decide,_,1393/100,CosetExterior.short (by decide),by convert CosetSquare.three using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have less := CosetDensity.fewer (v:=5) (t:=366) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => more S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := more S hs h; omega)
  have part := CosetDensity.raise (m:=2) (z:=1/4) (t:=490) (h:=177+22+5*(5)) (e:=5)
    lo hi g lim pc (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [CosetExterior.extra] using less)
    (.inl (.inr ⟨by decide,_,1073/100,CosetExterior.short (by decide),by convert CosetSquare.two using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have mid := CosetDensity.fewer (v:=57/20) (t:=490) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => part S (sub hs) (Finset.mem_filter.mp hs).2)
  have half := CosetDensity.raise (m:=2) (z:=1/4) (t:=530) (h:=154+22+5*(57/20)) (e:=57/20)
    lo hi g lim pc (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [CosetExterior.extra] using mid)
    (.inl (.inr ⟨by decide,_,1073/100,CosetExterior.short (by decide),by convert CosetSquare.again using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have three := CosetDensity.fewer (v:=12/5) (t:=530) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => half S (sub hs) (Finset.mem_filter.mp hs).2)
  have unit := SourceDensity.unit g (fun S hs h => by have := half S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have density := CosetDensity.raise (m:=1) (z:=0) (t:=600) (h:=101+22+5*(12/5)) (e:=12/5)
    lo hi g lim pc (.inl ⟨rfl,rfl⟩) s1 (by simpa [CosetExterior.extra] using three)
    (.inl (.inl ⟨57/10,by convert CosetSquare.unit using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have count := CosetWindow.dense_crooked (k:=(14*N+24)/25) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := density S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have e : 200*((Omitted N c F).card:ℝ)≤183*N := by
    exact_mod_cast (show 200*(Omitted N c F).card≤183*N by omega)
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have cross := mul_le_mul_of_nonneg_right cl
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground : (R:ℝ)≤N))
  have mem := (mem_ground N _).mp g.root_mem
  have cpos : 1≤c := by omega
  have tight : L≤640 := by
    by_cases big : 100≤L
    · have coarse := CosetProfile.profile lo hi g unit (u:=0) (by rw [mul_zero]; exact Nat.cast_nonneg _) (by norm_num) pc (PairedMiddle.broad cpos g.root_left.le lim pc)
      have move := mul_le_mul_of_nonneg_right (show (100:ℝ)≤L by exact_mod_cast big)
        (sub_nonneg.mpr cl)
      have lc := project nlo (Nat.cast_nonneg L) hw (x:=101/5) (y:=-1) (r:=991/100) (by
        dsimp only [CosetProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
          Width] at coarse ⊢
        linarith only [coarse,cross,e,move,cl,Nat.cast_nonneg (α:=ℝ) c])
        (335/1000) (56/100) (by norm_num [Check,Test])
      have lt : 1000*L<335*N := by exact_mod_cast (show 1000*(L:ℝ)<335*N by linarith only [lc.1])
      omega
    · omega
  have hH := CosetProfile.narrow tight
  have room : 2048*(14/25:ℝ)≤((N-c+1:ℕ):ℝ) := by
    have h : (1160:ℝ)≤((N-c+1:ℕ):ℝ) := by
      exact_mod_cast (show 1160≤N-c+1 by have := g.root_left; omega)
    linarith only [h]
  have gates := CosetProfile.profile lo hi g unit room (by norm_num) hH
    (CosetError.tight cpos g.root_left.le tight hH)
  suffices result : (1000:ℝ)*L≤320*N ∧ 3*(L:ℝ)+2*Width N L R≤2*N by
    rw [width] at result
    exact ⟨gates,by exact_mod_cast result.1,by exact_mod_cast result.2,by omega,unit,density⟩
  by_cases big : 110≤L
  · have move := mul_le_mul_of_nonneg_right (show (110:ℝ)≤L by exact_mod_cast big)
      (sub_nonneg.mpr cl)
    have p : (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (991/100)*N+(171/10)*L+(-1)*Width N L R+452 := by
      dsimp only [CosetProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
        Width] at gates ⊢
      linarith only [gates,cross,e,move,cl,Nat.cast_nonneg (α:=ℝ) c]
    have final := project nlo (Nat.cast_nonneg L) hw (r:=991/100) (x:=171/10) (y:=-1)
      (by linarith only [p]) (32/100) (54/100) (by norm_num [Check,Test])
    constructor
    · linarith only [final.1,nlo]
    · linarith only [p,nlo,sq_nonneg (Width N L R-(329/200)*L-25),
        sq_nonneg ((3359/20000)*(L:ℝ)-(561/10+(329/200)*25))]
  have tiny : (L:ℝ)≤110 := by exact_mod_cast (show L≤110 by omega)
  have move := mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (sub_nonneg.mpr cl)
  have bound := project nlo (Nat.cast_nonneg L) hw (r:=991/100) (x:=30) (y:=-1) (by
    dsimp only [CosetProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
      Width] at gates ⊢
    linarith only [gates,cross,e,move,cl,Nat.cast_nonneg (α:=ℝ) c])
    (4/10) (7/10) (by norm_num [Check,Test])
  constructor <;> linarith only [tiny,nlo,bound.2]

#print axioms actual
end
end JSP233.CosetAxes
