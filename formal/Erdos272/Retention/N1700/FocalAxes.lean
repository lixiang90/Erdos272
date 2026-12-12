module

public import Erdos272.Retention.N1700.FocalBasic
public import Erdos272.Retention.N1700.FocalProfile
public import Erdos272.Retention.N1700.FocalDensity
public import Erdos272.Counting.N1700.FocalKernel

@[expose] public section
namespace JSP233.FocalAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤1700*a*t ∧ 0≤1700*a*t^2-b*t-r ∧ d<1700*(1700*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 1700≤n) (hu : 0≤u)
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

theorem project {n l w r x y : ℝ} (lo : 1700≤n) (hl : 0≤l) (hw : 0≤w)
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
    (lo : 1700 ≤ N) (hi : N < 1800) (g : Start N c L R F P T) :
    FocalProfile.Gates N c L R (709/100) (-6-51/100) (Omitted N c F).card ∧
    1000*L≤320*N ∧ 3*L+2*(L+(N-R))≤2*N ∧
    200*(Omitted N c F).card≤187*N ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 594*N < 1000*S.card := by
  have nlo : (1700:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(26/5)*Width N L R+882 := by
    have raw := FocalBasic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have om := FocalAvoiders.actual_omitted (by omega : 1700≤N) (by omega : N<2^12)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(43/5)*N := by
    have t : 5*((Omitted N c F).card:ℝ)≤43*N := by
      unfold Omitted
      exact_mod_cast (show 5*(TerminalDeficit51.OmittedAvoiders N 12 F (c:ℤ)).card≤43*N by omega)
    linarith only [t]
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg L) hw (cost (207/5) (43/5) c11 init)
    (595/1000) (999/1000) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤999*N/1000 := by
    unfold Width at broad
    linarith only [broad.2]
  have size2 : 1000*L<595*N := by exact_mod_cast (show 1000*(L:ℝ)<595*N by linarith only [broad.1])
  have lt : L<R := by
    have upper : (L:ℝ)<R := by linarith only [w,nlo]
    exact_mod_cast upper
  have lim : L≤1120 := by omega
  have pc := FocalProfile.harmonic lim
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => FocalRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have over147 := FocalDensity.raise (m:=11) (z:=85758209/153679680) (t:=147) (h:=549+22+4*(193/20)) (e:=193/20)
    lo hi g lim pc (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inr (.inr ⟨by decide,_,1187/50,ExclusiveExterior.start,by convert FocalSquare.start using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s6 := CoverDensity.step (m:=6) g (fun S hs h => by have := over147 S hs h; omega)
  have over205 := FocalDensity.raise (m:=6) (z:=61/144+1/25+1/36) (t:=205) (h:=461+22+5*(91/10)) (e:=91/10)
    lo hi g lim pc (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))) s6 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (.inr ⟨by decide,_,2009/100,FocalExterior.six,by convert FocalSquare.six using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := over205 S hs h; omega)
  have over280 := FocalDensity.raise (m:=4) (z:=61/144) (t:=280) (h:=359+22+5*(87/10)) (e:=87/10)
    lo hi g lim pc (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (.inr ⟨by decide,_,161/10,FocalExterior.four,by convert FocalSquare.four using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := over280 S hs h; omega)
  have over346 := FocalDensity.raise (m:=3) (z:=13/36) (t:=346) (h:=290+22+5*(43/5)) (e:=43/5)
    lo hi g lim pc (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [FocalExterior.extra] using init)
    (.inl (.inr ⟨by decide,_,348/25,FocalExterior.short (by decide),by convert FocalSquare.three using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have omit346 := FocalDensity.fewer (v:=113/20) (t:=346) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over346 S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := over346 S hs h; omega)
  have over465 := FocalDensity.raise (m:=2) (z:=1/4) (t:=465) (h:=185+22+5*(113/20)) (e:=113/20)
    lo hi g lim pc (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit346)
    (.inl (.inr ⟨by decide,_,1073/100,FocalExterior.short (by decide),by convert FocalSquare.two using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have omit465 := FocalDensity.fewer (v:=31/10) (t:=465) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over465 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over510 := FocalDensity.raise (m:=2) (z:=1/4) (t:=510) (h:=158+22+5*(31/10)) (e:=31/10)
    lo hi g lim pc (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit465)
    (.inl (.inr ⟨by decide,_,1073/100,FocalExterior.short (by decide),by convert FocalSquare.again using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have omit510 := FocalDensity.fewer (v:=13/5) (t:=510) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over510 S (sub hs) (Finset.mem_filter.mp hs).2)
  have unit := SourceDensity.unit g (fun S hs h => by have := over510 S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have over585 := FocalDensity.raise (m:=1) (z:=0) (t:=585) (h:=104+22+5*(13/5)) (e:=13/5)
    lo hi g lim pc (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit510)
    (.inl (.inl ⟨57/10,by convert FocalSquare.unit using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have omit585 := FocalDensity.fewer (v:=49/25) (t:=585) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over585 S (sub hs) (Finset.mem_filter.mp hs).2)
  have density := FocalDensity.raise (m:=1) (z:=0) (t:=594) (h:=101+22+5*(49/25)) (e:=49/25)
    lo hi g lim pc (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit585)
    (.inl (.inl ⟨57/10,by convert FocalSquare.last using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have count := FocalWindow.dense_crooked (k:=(11*N+19)/20) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := density S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have e : 200*((Omitted N c F).card:ℝ)≤187*N := by
    exact_mod_cast (show 200*(Omitted N c F).card≤187*N by omega)
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have cross := mul_le_mul_of_nonneg_right cl
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground : (R:ℝ)≤N))
  have mem := (mem_ground N _).mp g.root_mem
  have cpos : 1≤c := by omega
  have tight : L≤640 := by
    by_cases big : 320≤L
    · have coarse := FocalProfile.profile lo hi g lt unit (u:=0) (by rw [mul_zero]; exact Nat.cast_nonneg _) (by norm_num) pc (PairedMiddle.broad cpos g.root_left.le lim pc)
      have move := mul_le_mul_of_nonneg_right (show (320:ℝ)≤L by exact_mod_cast big)
        (sub_nonneg.mpr cl)
      have lc := project nlo (Nat.cast_nonneg L) hw (x:=167/10) (y:=-1) (r:=988/100) (by
        dsimp only [FocalProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
          Width] at coarse ⊢
        linarith only [coarse,cross,e,move,cl,Nat.cast_nonneg (α:=ℝ) c])
        (340/1000) (56/100) (by norm_num [Check,Test])
      have lt : 1000*L<340*N := by exact_mod_cast (show 1000*(L:ℝ)<340*N by linarith only [lc.1])
      omega
    · omega
  have hH := FocalProfile.narrow tight
  have room : 2048*(51/100:ℝ)≤((N-c+1:ℕ):ℝ) := by
    have h : (1060:ℝ)≤((N-c+1:ℕ):ℝ) := by
      exact_mod_cast (show 1060≤N-c+1 by have := g.root_left; omega)
    linarith only [h]
  have gates := FocalProfile.profile lo hi g lt unit room (by norm_num) hH
    (CosetError.tight cpos g.root_left.le tight hH)
  suffices result : (1000:ℝ)*L≤320*N ∧ 3*(L:ℝ)+2*Width N L R≤2*N by
    rw [width] at result
    exact ⟨gates,by exact_mod_cast result.1,by exact_mod_cast result.2,by omega,unit,density⟩
  by_cases big : 320≤L
  · have move := mul_le_mul_of_nonneg_right (show (320:ℝ)≤L by exact_mod_cast big)
      (sub_nonneg.mpr cl)
    have p : (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (988/100)*N+(142/10)*L+(-1)*Width N L R+452 := by
      dsimp only [FocalProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
        Width] at gates ⊢
      linarith only [gates,cross,e,move,cl,Nat.cast_nonneg (α:=ℝ) c]
    have final := project nlo (Nat.cast_nonneg L) hw (r:=988/100) (x:=142/10) (y:=-1)
      (by linarith only [p]) (32/100) (54/100) (by norm_num [Check,Test])
    constructor
    · linarith only [final.1,nlo]
    · linarith only [p,nlo,sq_nonneg (Width N L R-(329/200)*L-23),
        sq_nonneg ((3359/20000)*(L:ℝ)-(502/10+(329/200)*23))]
  have tiny : (L:ℝ)≤320 := by exact_mod_cast (show L≤320 by omega)
  have move := mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (sub_nonneg.mpr cl)
  have bound := project nlo (Nat.cast_nonneg L) hw (r:=988/100) (x:=27) (y:=-1) (by
    dsimp only [FocalProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
      Width] at gates ⊢
    linarith only [gates,cross,e,move,cl,Nat.cast_nonneg (α:=ℝ) c])
    (4/10) (64/100) (by norm_num [Check,Test])
  constructor <;> linarith only [tiny,nlo,bound.2]

#print axioms actual
end
end JSP233.FocalAxes
