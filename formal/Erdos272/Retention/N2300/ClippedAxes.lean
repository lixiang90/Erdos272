module

public import Erdos272.Retention.N2300.ClippedBasic
public import Erdos272.Retention.N2300.ClippedProfile
public import Erdos272.Retention.N2300.ClippedDensity
public import Erdos272.Counting.N2300.ClippedKernel

@[expose] public section
namespace JSP233.ClippedAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤2300*a*t ∧ 0≤2300*a*t^2-b*t-r ∧ d<2300*(2300*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 2300≤n) (hu : 0≤u)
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

theorem project {n l w r x y : ℝ} (lo : 2300≤n) (hl : 0≤l) (hw : 0≤w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2≤r*n+x*l+y*w+882)
    (a b : ℝ) (ok : Check r x y a b) : l<a*n ∧ w<b*n := by
  constructor
  · apply below lo hl _ ok.1
    nlinarith only [p,sq_nonneg (w-(329/200)*l-y)]
  · apply below lo hw _ ok.2
    nlinarith only [p,sq_nonneg ((114959/40000)*l-(329/200)*w-x),sq_nonneg w]

open HarmonicAbel29

private theorem price {L : ℕ} (pos : 1≤L) (lim : L≤1300) : coefficient L≤79/2 := by
  have pre : Harmonic 1023≤753/100 :=
    (HarmonicSharp39.actual_harmonic_tight 1023 10 (by decide)).trans (by norm_num)
  have harm : Harmonic L≤781/100 := by
    rcases le_total L 1023 with le|le
    · exact ((harmonic_mono le).trans pre).trans (by norm_num)
    have h := DoubleProfile.extension _ _ le
    have u : (L:ℝ)≤1300 := by exact_mod_cast lim
    norm_num at h
    linarith only [h,u,pre]
  have one : (1:ℝ)≤L := by exact_mod_cast pos
  have log := Real.log_le_log (show (0:ℝ)<L by linarith only [one])
    (show (L:ℝ)≤2^10*(127/100) from (show (L:ℝ)≤1300 by exact_mod_cast lim).trans (by norm_num))
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at log
  have two : Real.log 2≤347/500 := Real.log_two_lt_d9.le.trans (by norm_num)
  have tail := Real.log_le_sub_one_of_pos (show (0:ℝ)<127/100 by norm_num)
  have up : Real.log L≤722/100 := by norm_num at log; linarith only [log,two,tail]
  have sq := pow_le_pow_left₀ (Real.log_nonneg one) up 2
  unfold coefficient
  linarith only [up,sq,harm]

private theorem small_price {L : ℕ} (pos : 1≤L) (lim : L≤860) :
    Harmonic L≤753/100 ∧ coefficient L≤181/5 := by
  have harm : Harmonic L≤753/100 :=
    (HarmonicSharp39.actual_harmonic_tight L 10 (by omega)).trans (by norm_num)
  have cap : (L:ℝ)≤860 := by exact_mod_cast lim
  have one : (1:ℝ)≤L := by exact_mod_cast pos
  have log := Real.log_le_log (show (0:ℝ)<L by linarith only [one])
    (show (L:ℝ)≤2^9*(114/100)^4 from cap.trans (by norm_num))
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at log
  have two : Real.log 2≤347/500 := Real.log_two_lt_d9.le.trans (by norm_num)
  have tail := Real.log_le_sub_one_of_pos (show (0:ℝ)<114/100 by norm_num)
  have up : Real.log L≤681/100 := by norm_num at log; linarith only [log,two,tail]
  have sq := pow_le_pow_left₀ (Real.log_nonneg one) up 2
  refine ⟨harm,?_⟩
  unfold coefficient
  linarith only [up,sq,harm]

set_option maxHeartbeats 2600000 in
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 2300 ≤ N) (hi : N < 2600) (g : Start N c L R F P T) :
    ClippedProfile.Gates N c L R (181/5) (753/100) (Omitted N c F).card ∧
    1000*L≤320*N ∧ 3*L+2*(L+(N-R))≤2*N ∧
    8*(Omitted N c F).card≤7*N ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 612*N < 1000*S.card := by
  have nlo : (2300:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (54/5+r)*N+(k+1/2)*L+(61/10)*Width N L R+882 := by
    have raw := ClippedBasic.profile lo (by omega) g k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have c14 : coefficient L ≤ 57 := (coefficient_at pos (show L < 2^14 by omega)).trans (by norm_num)
  have om := ClippedAvoiders.actual_omitted (by omega : 2300≤N) (by omega : N<2^12)
    g.root_mem g.legal g.near_card g.root
  have init : ((Omitted N c F).card:ℝ)≤(25/3)*N := by
    have t : 3*((Omitted N c F).card:ℝ)≤25*N := by
      unfold Omitted
      exact_mod_cast (show 3*(TerminalDeficit51.OmittedAvoiders N 12 F (c:ℤ)).card≤25*N by omega)
    linarith only [t]
  have raw := cost 57 (25/3) c14 init
  have first := project nlo (Nat.cast_nonneg L) hw raw (550/1000) (920/1000) (by norm_num [Check,Test])
  have size : 1000*L<550*N := by exact_mod_cast (show 1000*(L:ℝ)<550*N by linarith only [first.1])
  have small : L<2^11 := by omega
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos small).trans (by norm_num)
  have broad := project nlo (Nat.cast_nonneg L) hw (cost (207/5) (25/3) c11 init)
    (490/1000) (820/1000) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤820*N/1000 := by
    unfold Width at broad
    linarith only [broad.2]
  have size2 : 1000*L<490*N := by exact_mod_cast (show 1000*(L:ℝ)<490*N by linarith only [broad.1])
  have pc := price pos (by omega)
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have s11 := fun S hs ap miss => ClippedRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root (S:=S) hs ap miss
  have large := ClippedDensity.raise (m:=11) (z:=85758209/153679680) (t:=201)
    (h:=650+25+5*(37/4)) (e:=37/4) lo hi g small pc
    (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))) s11 (by
      norm_num [CoverExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inr ⟨by decide,_,128/5,ClippedExterior.start,by convert ClippedSquare.start using 1; norm_num⟩)
    (by decide) (by norm_num) (by norm_num)
  have s4 := CoverDensity.step (m:=4) g (fun S hs h => by have := large S hs h; omega)
  have fourth := ClippedDensity.raise (m:=4) (z:=61/144) (t:=265)
    (h:=535+25+5*(169/20)) (e:=169/20) lo hi g small pc (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) s4 (by
      norm_num [CoverExterior.extra,Width]
      linarith only [w,nlo,init])
    (.inr ⟨by decide,_,43/2,ClippedExterior.four,by convert ClippedSquare.four using 1; norm_num⟩)
    (by decide) (by norm_num) (by norm_num)
  have s3 := CoverDensity.step (m:=3) g (fun S hs h => by have := fourth S hs h; omega)
  have more := ClippedDensity.raise (m:=3) (z:=13/36) (t:=370) (h:=371+25+5*(25/3)) (e:=25/3)
    lo hi g small pc (.inr (.inr (.inl ⟨rfl,rfl⟩))) s3 (by simpa [CoverExterior.extra] using init)
    (.inr ⟨by decide,_,76/5,ClippedExterior.three,by convert ClippedSquare.three using 1; norm_num⟩)
    (by decide) (by norm_num) (by norm_num)
  have less := ClippedDensity.fewer (v:=5) (t:=370) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => more S (sub hs) (Finset.mem_filter.mp hs).2)
  have s2 := CoverDensity.step (m:=2) g (fun S hs h => by have := more S hs h; omega)
  have half := ClippedDensity.raise (m:=2) (z:=1/4) (t:=502) (h:=263) (e:=5) lo hi g small pc
    (.inr (.inl ⟨rfl,rfl⟩)) s2 (by simpa [CoverExterior.extra] using less)
    (.inr ⟨by decide,_,51/5,ClippedExterior.two,by convert ClippedSquare.two using 1; norm_num⟩)
    (by decide) (by norm_num) (by norm_num)
  have three := ClippedDensity.fewer (v:=27/10) (t:=502) (by decide) (by norm_num) lo (by omega) g.legal sub bad
    (fun S hs => half S (sub hs) (Finset.mem_filter.mp hs).2)
  have unit := SourceDensity.unit g (fun S hs h => by have := half S hs h; omega)
  have s1 (S) (hs : S∈F) (ap : IsAP S) (h : (c:ℤ)∉S) : Step S≤1 := (unit S hs ap h).le
  have density := ClippedDensity.raise (m:=1) (z:=0) (t:=612) (h:=122+25+5*(27/10)) (e:=27/10)
    lo hi g small pc (.inl ⟨rfl,rfl⟩) s1 (by simpa [CoverExterior.extra] using three)
    (.inl ⟨57/10,by convert ClippedSquare.unit using 1; norm_num⟩)
    (by decide) (by norm_num) (by norm_num)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have count := ClippedWindow.dense_crooked (k:=(29*N+49)/50) lo (by omega) (by omega) law (by omega) bad
    (fun S hs => by have := density S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have e : 8*((Omitted N c F).card:ℝ)≤7*N := by
    exact_mod_cast (show 8*(Omitted N c F).card≤7*N by omega)
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have cross := mul_le_mul_of_nonneg_right cl
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground : (R:ℝ)≤N))
  have lim : L≤860 := by
    by_cases big : 74≤L
    · have hc : Harmonic c≤823/100 :=
        (HarmonicSharp39.actual_harmonic_tight c 11 (by have := g.root_left; omega)).trans (by norm_num)
      have coarse := ClippedProfile.profile lo hi g unit pc hc
      have move := mul_le_mul_of_nonneg_right (show (74:ℝ)≤L by exact_mod_cast big)
        (sub_nonneg.mpr cl)
      have lc := project nlo (Nat.cast_nonneg L) hw (x:=158/5) (y:=-1) (r:=409/40) (by
        dsimp only [ClippedProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
          Width] at coarse ⊢
        linarith only [coarse,cross,e,move,cl,Nat.cast_nonneg (α:=ℝ) c])
        (33/100) (56/100) (by norm_num [Check,Test])
      have lt : 100*L<33*N := by exact_mod_cast (show 100*(L:ℝ)<33*N by linarith only [lc.1])
      omega
    · omega
  obtain ⟨hH,hp⟩ := small_price pos lim
  have gates := ClippedProfile.profile lo hi g unit hp ((harmonic_mono g.root_left.le).trans hH)
  suffices result : (1000:ℝ)*L≤320*N ∧ 3*(L:ℝ)+2*Width N L R≤2*N by
    rw [width] at result
    exact ⟨gates,by exact_mod_cast result.1,by exact_mod_cast result.2,by omega,unit,density⟩
  by_cases big : 74≤L
  · have move := mul_le_mul_of_nonneg_right (show (74:ℝ)≤L by exact_mod_cast big)
      (sub_nonneg.mpr cl)
    have final := project nlo (Nat.cast_nonneg L) hw (x:=279/10) (y:=-1) (r:=409/40) (by
      dsimp only [ClippedProfile.Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
        Width] at gates ⊢
      linarith only [gates,cross,e,move,cl,Nat.cast_nonneg (α:=ℝ) c])
      (313/1000) (526/1000) (by norm_num [Check,Test])
    constructor <;> linarith only [final.1,final.2,nlo]
  have tiny : (L:ℝ)≤74 := by exact_mod_cast (show L≤74 by omega)
  constructor <;> linarith only [tiny,nlo,broad.2]

#print axioms actual
end
end JSP233.ClippedAxes
