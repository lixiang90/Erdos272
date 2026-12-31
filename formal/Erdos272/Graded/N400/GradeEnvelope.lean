module

public import Erdos272.Graded.N400.GradeCross
public import Erdos272.Graded.N400.GradeProfile

@[expose] public section
namespace JSP233.GradeEnvelope
open StarCompletion DenseDeletion40 APGeometry APCount41 PrivatePairExistence
open FamilyReflect43 OutsideEnvelope43 Reflect37 InitialPreparation109474
open APPrepare49 PreparedClasses50 HarmonicAbel29 LocalRecovery208 CovarianceFamily214
open RootModel291012 GradeWindow GradeEscape
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {N c L R : ℕ} {F H : Finset (Finset ℤ)} {P T : Finset ℤ}

private theorem keep {d : ℤ} : escapes F d⊆Retained N 12 F := by
  intro S hs
  obtain ⟨mem,ap⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp mem).1,
    fun h => (Finset.mem_filter.mp h).2.1 ap⟩

private theorem rooted {d : ℤ} (lo : 400≤N) (hi : N≤696)
    (law : Legal (Ground N) F) (bad : B N<F.card)
    (root : ∀ S∈Retained N 12 F,¬IsAP S → d∈S) :
    ∀ S∈F,S.card≤cutoff N → d∈S := by
  intro S hs small
  by_contra miss
  apply not_le_of_gt bad
  apply short_omitter lo (by omega) law _ hs miss small
  intro V hv short
  obtain ⟨mem,crooked⟩ := Finset.mem_filter.mp hv
  apply root V _ crooked
  apply Finset.mem_sdiff.mpr
  refine ⟨mem,fun h => ?_⟩
  have := (Finset.mem_filter.mp h).2.2
  have := short.trans_le (show lastSize N≤cutoff N+1 from min_le_left ..)
  unfold cutoff at this
  omega

/-- Record the image of the specified root under reflection. The retained
avoiders include every avoiding progression, so at least two members
remain even on grounds with a reduced sparse cutoff. -/
theorem prepare_of_many {d : ℤ} (hd : d∈Ground N)
    (law : Legal (Ground N) F) (bad : B N<F.card)
    (full : ∀ S∈F,12*S.card≤N → d∈S) (face : GradeCross.Facing N F d)
    (many : 2≤(escapes F d).card) :
    ∃ H : Finset (Finset ℤ),∃ c L R : ℕ,∃ P T : Finset ℤ,
      ((H=F ∧ (c:ℤ)=d) ∨ (H=Family N F ∧ (c:ℤ)=Point N d)) ∧ H.card=F.card ∧ Start N c L R H P T := by
  have root (S) (hs : S∈Retained N 12 F) (crook : ¬IsAP S) : d∈S := by
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hs
    have sz : 12*S.card≤N := by
      by_contra! short
      exact no (Finset.mem_filter.mpr ⟨mem,crook,short⟩)
    exact full S mem sz
  obtain ⟨W,hw,side⟩ := face.1
  have pos : ∃ P∈Retained N 12 F,d∉P ∧ ((∀x∈P,x<d) ∨ ∀x∈P,d<x) :=
    ⟨W,keep hw,(Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2,side⟩
  have oriented : ∃ H : Finset (Finset ℤ), ∃ e∈Ground N,
      ((H=F ∧ e=d) ∨ (H=Family N F ∧ e=Point N d)) ∧ Legal (Ground N) H ∧ H.card=F.card ∧
      (∀ S∈Retained N 12 H, ¬IsAP S → e∈S) ∧
      ∃ V∈Avoiders (Retained N 12 H) e, ∀ x∈V,e<x := by
    obtain ⟨V,hv,out,l|r⟩ := pos
    · refine ⟨Family N F,Point N d,(point_ground N d).mpr hd,.inr ⟨rfl,rfl⟩,
        (family_legal_iff N F).mpr law,family_card N F,?_⟩
      rw [←family_retained]
      have h := actual_left_avoider_to_right (N:=N) hv out l
      exact ⟨(family_crooked_root_iff _ _ _).mpr root,FamilyReflect43.Set N V,h⟩
    exact ⟨F,d,hd,.inl ⟨rfl,rfl⟩,law,rfl,root,V,Finset.mem_filter.mpr ⟨hv,out⟩,r⟩
  obtain ⟨H,d,hd,hHF,hLH,hcardH,hrootH,right⟩ := oriented
  have high : B N<H.card := by omega
  have htwo : 2≤(Retained N 12 H).card := by
    have orig : 2≤(Retained N 12 F).card := many.trans (Finset.card_le_card keep)
    rcases hHF with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact orig
    rwa [FamilyReflect43.retained_card]
  obtain ⟨L,R,hLc,hLR,hRN,⟨P,hp,hL⟩,⟨T,ht,hR⟩,env⟩ :=
    actual_outside_member_envelope (actual_retained_legal hLH) htwo right
  have ground := (mem_ground N d).mp hd
  have cast : (d.toNat:ℤ)=d := by omega
  refine ⟨H,d.toNat,L,R,P,T,by rw [cast]; exact hHF,hcardH,?_,hLH,high.le,by omega,hLR,hRN,?_,
    (Finset.mem_filter.mp hp).1,?_,hL,(Finset.mem_filter.mp ht).1,?_,hR,?_⟩
  · rwa [cast]
  · simpa only [cast] using hrootH
  · rw [cast]; exact (Finset.mem_filter.mp hp).2
  · rw [cast]; exact (Finset.mem_filter.mp ht).2
  intro S hs miss
  rw [cast] at miss
  obtain ⟨⟨a,ha,h₁,_⟩,b,hb,h₂,_⟩ := env S (Finset.mem_filter.mpr ⟨hs,miss⟩)
  exact ⟨⟨a,ha,h₁⟩,b,hb,h₂⟩

theorem prepare {d : ℤ} (lo : 400≤N) (hi : N≤696) (hd : d∈Ground N)
    (law : Legal (Ground N) F) (bad : B N<F.card)
    (full : ∀ S∈F,S.card≤reach N → d∈S) (face : GradeCross.Facing N F d) :
    ∃ H : Finset (Finset ℤ),∃ c L R : ℕ,∃ P T : Finset ℤ,
      ((H=F ∧ (c:ℤ)=d) ∨ (H=Family N F ∧ (c:ℤ)=Point N d)) ∧ H.card=F.card ∧ Start N c L R H P T := by
  have short (S) (hs : S∈F) (sm : S.card≤cutoff N) : d∈S :=
    full S hs (by unfold cutoff at sm; unfold reach; split at sm <;> omega)
  have few := GradeOmitted.bound lo (by omega) hd law bad.le short
  have many := (GradeEscape.many lo (by omega) hd law bad short few).1
  exact prepare_of_many hd law bad (fun S hs sm => full S hs (by unfold reach; omega)) face (by omega)

/-- Exact charge for steps above m. The lower window R-c-1 stays
in the subtraction, so narrowing the endpoints improves the bound. -/
def exterior (N c L R m : ℕ) (z : ℝ) :=
  z*L*((N:ℝ)-R)+ChainHead.factor z*Width N L R+2+FocalExterior.extra m (Width N L R)+
  ((c-1:ℕ):ℝ)*(Dual1310Divisor.total m (N-c)-Dual1310Divisor.total m (R-c-1))

def X (N c L R : ℕ) (F : Finset (Finset ℤ)) :=
  (EX (PreparedAP (GenericRecovery291012.Readded N 12 F (c:ℤ)) c L) R).card

theorem outside (hi : N≤696) (g : Start N c L R F P T)
    {m : ℕ} {z : ℝ} (spec : FocalExterior.Spec m z)
    (steps : ∀ S∈escapes F c, Step S≤m) :
    (X N c L R F:ℝ)≤exterior N c L R m z := by
  let G := GenericRecovery291012.Readded N 12 F (c:ℤ)
  have sub : G⊆F := Finset.sdiff_subset
  have hG := ProfileCount67702.readded_legal g
  have hs := GenericRecovery291012.actual_retained_subset_readded N 12 F (c:ℤ)
  have hm := fun S hS => actual_EX_endpoints hG g.root_left (hs g.right_member) g.right_lower
    (ProfileCount67702.readded_outside g) (S:=S) hS
  let A := EX (PreparedAP G c L) R
  let U := A.filter (fun S => Step S≤m)
  let V := A.filter (fun S => ¬Step S≤m)
  have su : U⊆A := Finset.filter_subset _ _
  have sv : V⊆A := Finset.filter_subset _ _
  have loc {J} (inc : J⊆A) : Legal (Ground N) J :=
    ⟨fun S h => hG.1 S (hm S (inc h)).1,fun S h Y y => hG.2 S (hm S (inc h)).1 Y (hm Y (inc y)).1⟩
  have low (S) (h : S∈U) : (0:ℤ)≤Low S := le_trans (by decide : (0:ℤ)≤1)
    ((mem_ground N _).mp (hG.1 S (hm S (su h)).1 (low_spec (isAP_nonempty (hm S (su h)).2.1)).1)).1
  have head := ChainHead.head m z spec (Nat.zero_le L) (.inl rfl)
    (fun S h _ => low S h) (Nat.zero_le L) (.inl rfl) (fun S h _ => low S h) g.right_ground (loc su)
    (fun S h => (hm S (su h)).2.1)
    (fun S h => Finset.mem_Icc.mpr ⟨(hm S (su h)).2.2.2.1,(Finset.mem_filter.mp h).2⟩)
    (fun S h => (hm S (su h)).2.2.2.2)
  have root (S) (h : S∈V) : (c:ℤ)∈S := by
    by_contra miss
    obtain ⟨mem,ap,_⟩ := hm S (sv h)
    exact (Finset.mem_filter.mp h).2 (steps S
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sub mem,miss⟩,ap⟩))
  have tail := VisibleExterior.exterior (m:=m)
    g.root_mem (g.root_left.trans_le g.left_right) g.right_ground (by omega) (loc sv)
    (fun S h => (hm S (sv h)).2.1) root
    (fun _ h => Nat.lt_of_not_ge (Finset.mem_filter.mp h).2)
    (fun S h => ⟨(actual_prepared_AP_member (Finset.mem_filter.mp (sv h)).1).2.2.2.1,
      (hm S (sv h)).2.2.2.2.2⟩)
  have sum : U.card+V.card=A.card := Finset.card_filter_add_card_filter_not _
  change (A.card:ℝ)≤_
  rw [←sum,Nat.cast_add]
  simp only [Nat.cast_zero,zero_mul,zero_div,add_zero] at head
  exact add_le_add head tail

def saving (N c : ℕ) : ℝ :=
  if 321≤N-c then 65/100 else if 257≤N-c then 54/100 else 0

def rebate (N c L : ℕ) : ℝ :=
  if 340≤N-c then max 0 (ChainEnd.eraseCost 0 0 N L c) else 0

def widthCost (N c L R : ℕ) : ℝ :=
  (23359/80000)*(L:ℝ)^2+(164/1000)*L*((L:ℝ)-c)+((N:ℝ)-R)^2/2

/-- The coincident-endpoint inequality retains the exact harmonic
sum. Distinct endpoints allow cancellation of that sum. -/
def profile (N c L R : ℕ) (F : Finset (Finset ℤ)) : Prop :=
  let cost := widthCost N c L R-X N c L R F-(Omitted N c F).card+((N:ℝ)-R)/2+
    (CrowdedMoment.credit c+saving N c)*c
  cost+c*((L:ℝ)-c)/12≤7.5*N+(6.73+Harmonic L)*L-8.70*c+92 ∧
    (L<R → cost+rebate N c L≤6.5*N+8.65*L-7.20*c+83)

theorem shape (lo : 290≤N) (hi : N≤696) (g : Start N c L R F P T)
    (lim : L≤680) (long : ∀ S∈Avoiders F c, 3<S.card) :
    profile N c L R F := by
  let G := GenericRecovery291012.Readded N 12 F (c:ℤ)
  have sub : G⊆F := Finset.sdiff_subset
  have hs := GenericRecovery291012.actual_retained_subset_readded N 12 F (c:ℤ)
  have sm := ReaddedShort67702.actual_small_twoend g.root_mem g.root_left g.left_right
    g.right_ground (ProfileCount67702.readded_legal g) (hs g.right_member) g.right_avoids g.right_lower
    (hs g.left_member) g.left_avoids g.left_upper (by
      intro S hS
      obtain ⟨mem,_,sz⟩ := actual_small_AP_member hS
      by_contra miss
      have := long S (Finset.mem_filter.mpr ⟨sub mem,miss⟩)
      omega)
  have small : ((SmallAP G).card:ℝ)≤2*(N:ℝ)+ (-(N:ℝ)/2-(L:ℝ)/2-Width N L R+c+1) := by
    dsimp only [Width]; linarith only [sm]
  have save : PrefixPrepare.Savings (N-c+1) (saving N c) := by
    unfold saving PrefixPrepare.Savings; split_ifs <;> simp <;> omega
  have cap : saving N c≤1 := by unfold saving; split_ifs <;> norm_num
  let fee : ℝ := X N c L R F-129/200*L*((N:ℝ)-R)
  have ex : ((EX (PreparedAP G c L) R).card:ℝ)≤
      (129/200:ℝ)*L*((N:ℝ)-R)+Width N L R*Harmonic N+N-
      (1:ℝ)*N-Harmonic N*Width N L R+fee := by
    change (X N c L R F:ℝ)≤_
    unfold fee; exact le_of_eq (by ring)
  let v := PrefixPrepare.adjust N L c (3/2+((L:ℝ)-c)/12)
  have raw := @PrefixPrepare.raw N c L R lim F P T 1 (Harmonic N) fee
    (-(N:ℝ)/2-(L:ℝ)/2-Width N L R+c+1) g (by omega) (by omega) _ save cap
  unfold profile widthCost
  dsimp only
  constructor
  · have h := raw (δ:=0) (p0:=0) (i:=0) (.inl rfl) (.inl rfl) (.inl rfl) small ex
    dsimp only [Recovery208.WidthProfile,GeometryCost,Width,fee] at h
    linarith only [h]
  intro lt
  have mode : v≤v-rebate N c L ∨
      340≤N-c ∧ v-rebate N c L=v-ChainEnd.eraseCost 0 0 N L c := by
    unfold rebate
    split
    · rcases le_total 0 (ChainEnd.eraseCost 0 0 N L c) with h|h
      · exact .inr ⟨by assumption,by rw [max_eq_right h]⟩
      rw [max_eq_left h,sub_zero]; exact .inl le_rfl
    rw [sub_zero]; exact .inl le_rfl
  have h := raw (δ:=v-rebate N c L) (p0:=0) (i:=0) (.inr ⟨lt,mode⟩)
    (.inl rfl) (.inl rfl) small ex
  dsimp only [Recovery208.WidthProfile,GeometryCost,Width,fee,v,PrefixPrepare.adjust] at h
  linarith only [h]

/-- All avoiding progressions have step at most eleven, and their
largest left endpoint is bounded by the minimum avoiding length. -/
theorem measured (lo : 400≤N) (hi : N≤696) (g : Start N c L R F P T) (bad : B N<F.card) :
    L+N/11≤N+1 ∧ (Omitted N c F).card<GradeOmitted.factor N*N ∧
    (∀ S∈escapes F c, Step S≤11) ∧ profile N c L R F := by
  have full := rooted lo hi g.legal bad g.root
  have long := transversal lo hi g.legal bad full
  have hp := (Finset.mem_sdiff.mp g.right_member).1
  have span := long P (Finset.mem_filter.mpr ⟨hp,g.right_avoids⟩)
  have sub : P⊆Finset.Icc (L:ℤ) (N:ℤ) := fun z hz =>
    Finset.mem_Icc.mpr ⟨g.right_lower z hz,((mem_ground N z).mp (g.legal.1 P hp hz)).2⟩
  have num := Finset.card_le_card sub
  rw [Int.card_Icc] at num
  unfold reach at span
  refine ⟨by omega,?_,?_,shape (by omega) hi g (by omega)
    (fun S hs => by have := long S hs; unfold reach at this; omega)⟩
  · apply lt_of_le_of_lt _ (GradeOmitted.bound lo (by omega) g.root_mem g.legal bad.le full)
    apply Finset.card_le_card
    intro S hs
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp hs
    obtain ⟨m,b,_⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,b⟩,out⟩
  intro S hs
  obtain ⟨h,ap⟩ := Finset.mem_filter.mp hs
  have enough := long S h
  unfold reach at enough
  have ne := isAP_nonempty ap
  have inc := g.legal.1 S (Finset.mem_filter.mp h).1
  have low := (mem_ground N _).mp (inc (low_spec ne).1)
  have high := (mem_ground N _).mp (inc (high_spec ne).1)
  have width := (ShortAP208.actual_root_position inc ap (by omega) (low_spec ne).1).2.2.2
  by_contra! no
  have bound := mul_le_mul_of_nonneg_left (show (12:ℤ)≤Step S by omega) (Int.natCast_nonneg (S.card-1))
  omega

/-- A single quadratic test for the projected distance a = L-c. -/
private theorem project {n a b c x e q r : ℝ}
    (eq : a+c≤n) (large : 180≤a) (nc : 0≤c)
    (cap : x≤(0.56*a+0.645*c)*b+2.03*(a+c+b)+0.69*c+10)
    (rough : 0.2919875*(a+c)^2+0.164*(a+c)*a+b^2/2-x-e+b/2+10.65*c+c*a/12≤
      7.5*n+13.84*(a+c)+92)
    (split : b=n-(a+c) ∨
      0.2919875*(a+c)^2+0.164*(a+c)*a+b^2/2-x-e+b/2+9.15*c≤6.5*n+8.65*(a+c)+83)
    (paid : e≤q*n) (slope : n≤r*a)
    (ok : (7.5+q)*r+18≤0.167*n ∧ (6.5+q)*r+12.2≤0.299*a)
    (pos : 0≤q) : False := by
  let y := b-0.56*a-0.645*c-1.53
  have high := mul_le_mul_of_nonneg_right ok.1 (by linarith : 0≤a)
  have low := mul_le_mul_of_nonneg_right ok.2 (by linarith : 0≤a)
  have ac := mul_le_mul_of_nonneg_right large nc
  have upper := mul_nonneg (sub_nonneg.mpr slope) pos
  rcases split with h|h
  · have tangent := sq_nonneg (y-0.2*a)
    unfold y at tangent
    rw [h] at cap rough tangent
    linarith only [cap,rough,tangent,ac,nc,high,upper,paid,slope,large,sq_nonneg a,sq_nonneg c,
      mul_le_mul_of_nonneg_right (show a≤n by linarith) (show 0≤a by linarith)]
  have sqy := sq_nonneg y
  unfold y at sqy
  linarith only [cap,h,sqy,ac,nc,low,upper,paid,slope,large,sq_nonneg a,sq_nonneg c]

def percent (n : ℕ) := if n<460 then 48 else if n<647 then 40 else 32

private theorem conversion {a e : ℕ} (lo : 400≤N) (cap : e<GradeOmitted.factor N*N)
    (high : percent N*N≤100*a) :
    ∃ q r : ℝ,(e:ℝ)≤q*N ∧ (N:ℝ)≤r*a ∧
      ((7.5+q)*r+18≤0.167*N ∧ (6.5+q)*r+12.2≤0.299*a) ∧ 0≤q := by
  have use {u v : ℕ} (fee : e≤u*N) (slope : v*N≤100*a) :
      (e:ℝ)≤u*(N:ℝ) ∧ (v:ℝ)*N≤100*(a:ℝ) := by exact_mod_cast And.intro fee slope
  unfold percent at high
  unfold GradeOmitted.factor at cap
  split at high
  · have z := use (u:=15) (by split_ifs at cap <;> omega) high
    refine ⟨15,25/12,?_⟩
    have n : (400:ℝ)≤N := by exact_mod_cast lo
    norm_num at z
    constructor
    · exact z.1
    exact ⟨by linarith,⟨by linarith,by linarith⟩,by norm_num⟩
  split at high
  · have z := use (u:=10) (by split_ifs at cap <;> omega) high
    have n : (460:ℝ)≤N := by exact_mod_cast (by omega : 460≤N)
    norm_num at z
    exact ⟨10,5/2,z.1,by linarith,⟨by linarith,by linarith⟩,by norm_num⟩
  have z := use (u:=9) (by split_ifs at cap <;> omega) high
  have n : (647:ℝ)≤N := by exact_mod_cast (by omega : 647≤N)
  norm_num at z
  exact ⟨9,25/8,z.1,by linarith,⟨by linarith,by linarith⟩,by norm_num⟩

theorem gap_impossible (hi : N≤696) (g : Start N c L R F P T)
    (steps : ∀ S∈escapes F c, Step S≤11) (form : profile N c L R F)
    (lim : L≤680) (lower : 180≤L-c ∧ 211≤N-c)
    {q r : ℝ} (paid : ((Omitted N c F).card:ℝ)≤q*N) (ratio : (N:ℝ)≤r*↑(L-c))
    (ok : (7.5+q)*r+18≤0.167*N ∧ (6.5+q)*r+12.2≤0.299*↑(L-c)) (pos : 0≤q) :
    False := by
  obtain ⟨base,extra⟩ := form
  have cl := g.root_left
  have lr := g.left_right
  have rn := g.right_ground
  have cg := (mem_ground N _).mp g.root_mem
  let z : ℝ := 85758209/153679680
  have spec : FocalExterior.Spec 11 z := .inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))
  have bound := outside hi g spec steps
  have tail := FlankDivisor.short_window (a:=R-c-1) spec (by omega) lower.2 (by omega)
  have save : 0≤saving N c := by unfold saving; split_ifs <;> norm_num
  have ret : 0≤rebate N c L := by unfold rebate; split; exact le_max_left ..; exact le_rfl
  have harm := Dual1310Harmonic.bound 680 7110 (by omega : L≤680) (by decide +kernel)
  have cn := Nat.cast_nonneg (α:=ℝ) c
  have ln := Nat.cast_nonneg (α:=ℝ) L
  have ar : (0:ℝ)≤L-(c:ℝ) := sub_nonneg.mpr (by exact_mod_cast cl.le)
  have br : (0:ℝ)≤N-(R:ℝ) := sub_nonneg.mpr (by exact_mod_cast rn)
  have credit := mul_le_mul_of_nonneg_right (add_le_add (CrowdedMoment.all c) save) cn
  rw [Nat.cast_sub cl.le] at ok ratio
  refine project (n:=N) (a:=(L:ℝ)-c) (b:=(N:ℝ)-R) (c:=c) (x:=X N c L R F)
    (by linarith only [show (L:ℝ)≤N by exact_mod_cast lr.trans rn])
    (by
      rw [←Nat.cast_sub cl.le]
      exact_mod_cast lower.1) cn ?_ ?_ ?_ paid ratio ok pos
  · rw [Nat.cast_sub (by omega : c≤N),Nat.cast_sub (by omega : 1≤R-c),
      Nat.cast_sub (by omega : c≤R),Nat.cast_one] at tail
    have mul := mul_le_mul_of_nonneg_left tail (sub_nonneg.mpr
      (show (1:ℝ)≤c by exact_mod_cast (show 1≤c by omega)))
    unfold exterior at bound
    rw [Nat.cast_sub (by omega : 1≤c)] at bound
    norm_num [z,FlankDivisor.gain,ChainHead.factor,FocalExterior.extra,Width] at mul bound
    linarith only [bound,mul,mul_nonneg ar br,br]
  · unfold widthCost at base
    linarith only [base,credit,mul_le_mul_of_nonneg_right harm ln]
  rcases lr.eq_or_lt with eq|lt
  · left; rw [eq]; ring
  right
  have more := extra lt
  unfold widthCost at more
  linarith only [more,credit,ret]

theorem distance (lo : 400≤N) (hi : N≤696) (g : Start N c L R F P T) (bad : B N<F.card) :
    100*(L-c)<percent N*N := by
  obtain ⟨len,e,steps,form⟩ := measured lo hi g bad
  have := g.root_left
  by_contra! high
  obtain ⟨q,r,paid,ratio,ok,pos⟩ := conversion lo e high
  have lower : 180≤L-c ∧ 211≤N-c := by unfold percent at high; split_ifs at high <;> omega
  exact gap_impossible hi g steps form (by omega) lower paid ratio ok pos

open APClasses88404 NonIntervalAP47

/-- An avoiding interval must start strictly past c and at most at L.
Its right endpoint lies in [R,N]. -/
theorem intervals (g : Start N c L R F P T) :
    (StepAP (escapes F c) 1).card≤(L-c)*(N-R+1) := by
  let J := Finset.Ioc (c:ℤ) L ×ˢ Finset.Icc (R:ℤ) N
  have inc : StepAP (escapes F c) 1⊆J.image (fun t => Finset.Icc t.1 t.2) := by
    intro S hs
    have hit := APClasses88404.subset _ _ hs
    obtain ⟨p,ap⟩ := ap_at hs
    obtain ⟨a,b,h⟩ := actual_step_one_interval ap
    have mm := (Finset.mem_filter.mp hit).1
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp mm
    obtain ⟨⟨x,hx,xl⟩,y,hy,yr⟩ := g.outside S (keep hit) out
    have span := g.legal.1 S mem
    rw [h,Finset.mem_Icc] at hx hy
    rw [h] at out span
    have low := g.root_left
    have lr := g.left_right
    have right := (mem_ground N b).mp (span (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩))
    have left : (c:ℤ)<a := by
      by_contra! le
      exact out (Finset.mem_Icc.mpr ⟨le,by omega⟩)
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr
      ⟨Finset.mem_Ioc.mpr ⟨left,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,right.2⟩⟩,h.symm⟩
  apply (Finset.card_le_card inc).trans
  apply Finset.card_image_le.trans
  unfold J
  rw [Finset.card_product,Int.card_Ioc,Int.card_Icc]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- A normalized copy of the family with the two extremal avoiders.
The unrounded profile and the individual step budgets remain available. -/
def Possible (N : ℕ) (F : Finset (Finset ℤ)) : Prop :=
  ∃ H : Finset (Finset ℤ),∃ c L R : ℕ,∃ P T : Finset ℤ,
    (H=F ∨ H=Family N F) ∧ H.card=F.card ∧ Start N c L R H P T ∧
    GradeCross.Facing N H c ∧ L+N/11≤N+1 ∧ (Omitted N c H).card<GradeOmitted.factor N*N ∧
    (∀ S∈escapes H c,Step S≤11) ∧ profile N c L R H ∧
    100*(L-c)<percent N*N ∧ (StepAP (escapes H c) 1).card≤(L-c)*(N-R+1) ∧
    (X N c L R H:ℝ)≤exterior N c L R 11 (85758209/153679680)

theorem necessary {d : ℤ} (lo : 400≤N) (hi : N≤696) (hd : d∈Ground N)
    (law : Legal (Ground N) F) (bad : B N<F.card)
    (full : ∀ S∈F,S.card≤reach N → d∈S) (face : GradeCross.Facing N F d) :
    Possible N F := by
  obtain ⟨H,c,L,R,P,T,copy,card,g⟩ := prepare lo hi hd law bad full face
  have large : B N<H.card := card.symm ▸ bad
  have short := rooted lo hi g.legal large g.root
  have counts := GradeOmitted.bound lo (by omega) g.root_mem g.legal large.le short
  have direction := GradeCross.orient lo hi g.root_mem g.legal large short counts
  obtain ⟨size,bill,steps,form⟩ := measured lo hi g large
  exact ⟨H,c,L,R,P,T,copy.imp And.left And.left,card,g,direction,size,bill,steps,form,distance lo hi g large,
    intervals g,outside hi g (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) steps⟩

end
end JSP233.GradeEnvelope
