module

public import Erdos272.Retention.N1600.SpikeBasic
public import Erdos272.Retention.N1600.SpikeProfile
public import Erdos272.Retention.N1600.SpikeDensity
public import Erdos272.Counting.N1600.SpikeKernel

@[expose] public section
namespace JSP233.SpikeAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤1600*a*t ∧ 0≤1600*a*t^2-b*t-r ∧ d<1600*(1600*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 1600≤n) (hu : 0≤u)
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

theorem project {n l w r x y : ℝ} (lo : 1600≤n) (hl : 0≤l) (hw : 0≤w)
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
    (lo : 1600 ≤ N) (hi : N < 1700) (g : Start N c L R F P T) :
    SpikeProfile.Gates N c L R (697/100) (-6-1/2) (Omitted N c F).card ∧
    200*(Omitted N c F).card≤187*N ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 593*N < 1000*S.card := by
  have nlo : (1600:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(26/5)*Width N L R+882 := by
    have raw := SpikeBasic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have om := SpikeAvoiders.actual_omitted (by omega : 1600≤N) (by omega : N<2^11)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(42/5)*N := by
    have t : 5*((Omitted N c F).card:ℝ)≤42*N := by
      unfold Omitted
      exact_mod_cast (show 5*(TerminalDeficit51.OmittedAvoiders N 12 F (c:ℤ)).card≤42*N by omega)
    linarith only [t]
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg L) hw (cost (207/5) (42/5) c11 init)
    (62/100) (104/100) (by norm_num [Check,Test])
  have size2 : 100*L<62*N := by exact_mod_cast (show 100*(L:ℝ)<62*N by linarith only [broad.1])
  have lim : L≤1120 := by omega
  have pc := SpikeProfile.harmonic lim
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => SpikeRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have seed := (SpikeProfile.early lo hi g (p:=0) (.inl rfl) (z:=85758209/153679680)
    (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 lim pc).1 (by norm_num) le_rfl
  have mid := project nlo (Nat.cast_nonneg L) hw (r:=1845/100) (x:=771/25) (y:=0) (by
    have width := broad.2
    norm_num [FocalExterior.extra,Width] at seed width ⊢
    linarith only [seed,width,init,nlo]) (51/100) (86/100) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤86*N/100 := by
    unfold Width at mid
    linarith only [mid.2]
  have lt : L<R := by
    have upper : (L:ℝ)<R := by linarith only [w,nlo]
    exact_mod_cast upper
  have bound : 100*L<51*N := by exact_mod_cast (show 100*(L:ℝ)<51*N by linarith only [mid.1])
  have smallL : L≤867 := by omega
  have over146 := SpikeDensity.raise (m:=11) (z:=85758209/153679680) (t:=146) (h:=520+37/2+4*(93/10)) (e:=93/10)
    lo hi g lt smallL (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) s11 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inr (.inr ⟨by decide,_,2339/100,ExclusiveExterior.start,by convert SpikeSquare.start using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s6 := CoverDensity.step (m:=6) g (fun S hs h => by have := over146 S hs h; omega)
  have over205 := SpikeDensity.raise (m:=6) (z:=61/144+1/25+1/36) (t:=205) (h:=443+37/2+4*(44/5)) (e:=44/5)
    lo hi g lt smallL (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))) s6 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inr (.inr ⟨by decide,_,20,FocalExterior.six,by convert SpikeSquare.six using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := over205 S hs h; omega)
  have over280 := SpikeDensity.raise (m:=4) (z:=61/144) (t:=280) (h:=346+37/2+5*(17/2)) (e:=17/2)
    lo hi g lt smallL (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 (by
      norm_num [FocalExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inl (.inr ⟨by decide,_,1633/100,FocalExterior.four,by convert SpikeSquare.four using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := over280 S hs h; omega)
  have over338 := SpikeDensity.raise (m:=3) (z:=13/36) (t:=338) (h:=283+37/2+5*(42/5)) (e:=42/5)
    lo hi g lt smallL (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [FocalExterior.extra] using init)
    (.inl (.inr ⟨by decide,_,14,FocalExterior.short (by decide),by convert SpikeSquare.three using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have omit338 := SpikeAvoiders.fewer (v:=117/20) (t:=338) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over338 S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := over338 S hs h; omega)
  have over452 := SpikeDensity.raise (m:=2) (z:=1/4) (t:=452) (h:=185+37/2+5*(117/20)) (e:=117/20)
    lo hi g lt smallL (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit338)
    (.inl (.inr ⟨by decide,_,1069/100,FocalExterior.short (by decide),by convert SpikeSquare.two using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have omit452 := SpikeAvoiders.fewer (v:=327/100) (t:=452) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over452 S (sub hs) (Finset.mem_filter.mp hs).2)
  have over501 := SpikeDensity.raise (m:=2) (z:=1/4) (t:=501) (h:=3145/20+37/2+5*(327/100)) (e:=327/100)
    lo hi g lt smallL (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [FocalExterior.extra] using omit452)
    (.inl (.inr ⟨by decide,_,54/5,FocalExterior.short (by decide),by convert SpikeSquare.again using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have omit501 := SpikeAvoiders.fewer (v:=133/50) (t:=501) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over501 S (sub hs) (Finset.mem_filter.mp hs).2)
  have unit := SourceDensity.unit g (fun S hs h => by have := over501 S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have over582 := SpikeDensity.raise (m:=1) (z:=0) (t:=582) (h:=1013/10+37/2+5*(133/50)) (e:=133/50)
    lo hi g lt smallL (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit501)
    (.inl (.inl ⟨57/10,by convert SpikeSquare.unit using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have omit582 := SpikeAvoiders.fewer (v:=197/100) (t:=582) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => over582 S (sub hs) (Finset.mem_filter.mp hs).2)
  have density := SpikeDensity.raise (m:=1) (z:=0) (t:=593) (h:=973/10+37/2+5*(197/100)) (e:=197/100)
    lo hi g lt smallL (.inl ⟨rfl,rfl⟩) s1 (by simpa [FocalExterior.extra] using omit582)
    (.inl (.inl ⟨57/10,by convert SpikeSquare.last using 1; norm_num⟩))
    (by decide) (by norm_num) (by norm_num)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have count := SpikeWindow.dense_crooked (k:=(11*N+19)/20) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := density S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have e : 200*((Omitted N c F).card:ℝ)≤187*N := by
    exact_mod_cast (show 200*(Omitted N c F).card≤187*N by omega)
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have cross := mul_le_mul_of_nonneg_right cl
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground : (R:ℝ)≤N))
  have mem := (mem_ground N _).mp g.root_mem
  have cpos : 1≤c := by omega
  have fee : SpikePrepare.fee L c≤420 := by unfold SpikePrepare.fee; split <;> norm_num
  have tight : L≤575 := by
    by_cases big : 320≤L
    · have coarse := SpikeProfile.profile lo hi g lt unit (u:=0) (by rw [mul_zero]; exact Nat.cast_nonneg _) (by norm_num) pc (PairedMiddle.broad cpos g.root_left.le lim pc)
      have move := mul_le_mul_of_nonneg_right (show (320:ℝ)≤L by exact_mod_cast big)
        (sub_nonneg.mpr cl)
      have lc := project nlo (Nat.cast_nonneg L) hw (x:=161/10) (y:=-1) (r:=983/100) (by
        dsimp only [SpikeProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
          Width] at coarse ⊢
        linarith only [coarse,cross,e,move,cl,fee,Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) c])
        (338/1000) (57/100) (by norm_num [Check,Test])
      have lt : 1000*L<338*N := by exact_mod_cast (show 1000*(L:ℝ)<338*N by linarith only [lc.1])
      omega
    · omega
  have hH := SpikeProfile.narrow (L:=L) (by omega)
  have room : 2048*(1/2:ℝ)≤((N-c+1:ℕ):ℝ) := by
    have h : (1024:ℝ)≤((N-c+1:ℕ):ℝ) := by
      exact_mod_cast (show 1024≤N-c+1 by have := g.root_left; omega)
    linarith only [h]
  have gates := SpikeProfile.profile lo hi g lt unit room (by norm_num) hH
    (CosetError.tight cpos g.root_left.le (by omega) (by linarith only [hH]))
  exact ⟨gates,by omega,unit,density⟩

#print axioms actual
end
end JSP233.SpikeAxes
