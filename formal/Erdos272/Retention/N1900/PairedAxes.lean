module

public import Erdos272.Retention.N1900.PairedBasic
public import Erdos272.Retention.N1900.PairedProfile
public import Erdos272.Retention.N1900.PairedDensity
public import Erdos272.Counting.N1900.PairedKernel

@[expose] public section
namespace JSP233.PairedAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤1900*a*t ∧ 0≤1900*a*t^2-b*t-r ∧ d<1900*(1900*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 1900≤n) (hu : 0≤u)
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

theorem project {n l w r x y : ℝ} (lo : 1900≤n) (hl : 0≤l) (hw : 0≤w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2≤r*n+x*l+y*w+882)
    (a b : ℝ) (ok : Check r x y a b) : l<a*n ∧ w<b*n := by
  constructor
  · apply below lo hl _ ok.1
    nlinarith only [p,sq_nonneg (w-(329/200)*l-y)]
  · apply below lo hw _ ok.2
    nlinarith only [p,sq_nonneg ((114959/40000)*l-(329/200)*w-x),sq_nonneg w]

open HarmonicAbel29

set_option maxHeartbeats 2600000 in
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 1900 ≤ N) (hi : N < 2000) (g : Start N c L R F P T) :
    PairedProfile.Gates N c L R (722/100) (-(56/10)) (Omitted N c F).card ∧
    1000*L≤320*N ∧ 3*L+2*(L+(N-R))≤2*N ∧
    8*(Omitted N c F).card≤7*N ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 610*N < 1000*S.card := by
  have nlo : (1900:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(26/5)*Width N L R+882 := by
    have raw := PairedBasic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have om := PairedAvoiders.actual_omitted (by omega : 1900≤N) (by omega : N<2^12)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(42/5)*N := by
    have t : 5*((Omitted N c F).card:ℝ)≤42*N := by
      unfold Omitted
      exact_mod_cast (show 5*(TerminalDeficit51.OmittedAvoiders N 12 F (c:ℤ)).card≤42*N by omega)
    linarith only [t]
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg L) hw (cost (207/5) (42/5) c11 init)
    (550/1000) (920/1000) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤920*N/1000 := by
    unfold Width at broad
    linarith only [broad.2]
  have size2 : 1000*L<550*N := by exact_mod_cast (show 1000*(L:ℝ)<550*N by linarith only [broad.1])
  have lim : L≤1120 := by omega
  have pc := PairedProfile.harmonic lim
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => PairedRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have large := PairedDensity.raise (m:=11) (z:=85758209/153679680) (t:=203) (h:=533+22+4*(47/5)) (e:=47/5)
    lo hi g lim pc (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))) s11 (by
      norm_num [CoverExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inr (.inr ⟨by decide,_,2353/100,ExclusiveExterior.start,by convert PairedSquare.start using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := large S hs h; omega)
  have fourth := PairedDensity.raise (m:=4) (z:=61/144) (t:=252) (h:=456+22+5*(17/2)) (e:=17/2)
    lo hi g lim pc (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 (by
      norm_num [CoverExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (.inr ⟨by decide,_,1019/50,ExclusiveExterior.four,by convert PairedSquare.four using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := fourth S hs h; omega)
  have more := PairedDensity.raise (m:=3) (z:=13/36) (t:=355) (h:=316+22+5*(42/5)) (e:=42/5)
    lo hi g lim pc (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [CoverExterior.extra] using init)
    (.inl (.inr ⟨by decide,_,1433/100,ExclusiveExterior.three,by convert PairedSquare.three using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have less := PairedDensity.fewer (v:=27/5) (t:=355) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => more S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := more S hs h; omega)
  have part := PairedDensity.raise (m:=2) (z:=1/4) (t:=490) (h:=186+22+5*(27/5)) (e:=27/5)
    lo hi g lim pc (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [CoverExterior.extra] using less)
    (.inl (.inr ⟨by decide,_,511/50,ExclusiveExterior.two,by convert PairedSquare.two using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have mid := PairedDensity.fewer (v:=14/5) (t:=490) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => part S (sub hs) (Finset.mem_filter.mp hs).2)
  have half := PairedDensity.raise (m:=2) (z:=1/4) (t:=530) (h:=159+22+5*(14/5)) (e:=14/5)
    lo hi g lim pc (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [CoverExterior.extra] using mid)
    (.inl (.inr ⟨by decide,_,511/50,ExclusiveExterior.two,by convert PairedSquare.again using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have three := PairedDensity.fewer (v:=12/5) (t:=530) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => half S (sub hs) (Finset.mem_filter.mp hs).2)
  have unit := SourceDensity.unit g (fun S hs h => by have := half S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have density := PairedDensity.raise (m:=1) (z:=0) (t:=610) (h:=100+22+5*(12/5)) (e:=12/5)
    lo hi g lim pc (.inl ⟨rfl,rfl⟩) s1 (by simpa [CoverExterior.extra] using three)
    (.inl (.inl ⟨57/10,by convert PairedSquare.unit using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have count := PairedWindow.dense_crooked (k:=(29*N+49)/50) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := density S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have e : 8*((Omitted N c F).card:ℝ)≤7*N := by
    exact_mod_cast (show 8*(Omitted N c F).card≤7*N by omega)
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have cross := mul_le_mul_of_nonneg_right cl
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground : (R:ℝ)≤N))
  have mem := (mem_ground N _).mp g.root_mem
  have cpos : 1≤c := by omega
  have tight : L≤700 := by
    by_cases big : 100≤L
    · have coarse := PairedProfile.profile lo hi g unit pc (PairedMiddle.broad cpos g.root_left.le lim pc)
      have move := mul_le_mul_of_nonneg_right (show (100:ℝ)≤L by exact_mod_cast big)
        (sub_nonneg.mpr cl)
      have lc := project nlo (Nat.cast_nonneg L) hw (x:=101/5) (y:=-1) (r:=397/40) (by
        dsimp only [PairedProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
          Width] at coarse ⊢
        linarith only [coarse,cross,e,move,cl,Nat.cast_nonneg (α:=ℝ) c])
        (33/100) (56/100) (by norm_num [Check,Test])
      have lt : 100*L<33*N := by exact_mod_cast (show 100*(L:ℝ)<33*N by linarith only [lc.1])
      omega
    · omega
  have hH := PairedProfile.narrow tight
  have gates := PairedProfile.profile lo hi g unit hH (PairedMiddle.narrow cpos g.root_left.le tight hH)
  suffices result : (1000:ℝ)*L≤320*N ∧ 3*(L:ℝ)+2*Width N L R≤2*N by
    rw [width] at result
    exact ⟨gates,by exact_mod_cast result.1,by exact_mod_cast result.2,by omega,unit,density⟩
  by_cases big : 100≤L
  · have move := mul_le_mul_of_nonneg_right (show (100:ℝ)≤L by exact_mod_cast big)
      (sub_nonneg.mpr cl)
    have p : (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (397/40)*N+(94/5)*L+(-1)*Width N L R+882 := by
      dsimp only [PairedProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
        Width] at gates ⊢
      linarith only [gates,cross,e,move,cl,Nat.cast_nonneg (α:=ℝ) c]
    have final := project nlo (Nat.cast_nonneg L) hw p
      (316/1000) (532/1000) (by norm_num [Check,Test])
    constructor
    · linarith only [final.1,nlo]
    -- Bound the combination directly. The two individual extrema cannot occur together.
    · linarith only [p,nlo,sq_nonneg (Width N L R-(329/200)*L-25),
        sq_nonneg ((3359/20000)*(L:ℝ)-(289/5+(329/200)*25))]
  have tiny : (L:ℝ)≤100 := by exact_mod_cast (show L≤100 by omega)
  constructor <;> linarith only [tiny,nlo,broad.2]

#print axioms actual
end
end JSP233.PairedAxes
