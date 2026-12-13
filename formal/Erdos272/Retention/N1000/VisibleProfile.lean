module

public import Erdos272.Retention.N1000.VisibleRoot
public import Erdos272.Retention.N1000.VisibleExterior
public import Erdos272.Retention.N1000.VisiblePrepare
public import Erdos272.Retention.N1310.Dual1310Exterior
public import Erdos272.Retention.N1310.Dual1310Prepare
public import Erdos272.Retention.N1700.FocalTailSteps
public import Erdos272.Arithmetic.N1000.VisibleSquare
public import Erdos272.Arithmetic.N1050.CrowdedDivisor
public import Erdos272.Retention.N1120.JointEven

@[expose] public section
namespace JSP233.VisibleProfile
open StarCompletion APGeometry APCount41 APPrepare49 PreparedClasses50
open HarmonicAbel29 LocalRecovery208 CovarianceFamily214 RootModel291012
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The unit-step estimate keeps the gain from the distance L-c. -/
def Gates (N c L R : ℕ) (k w e : ℝ) : Prop :=
  ShortSupplyProfile20258.alpha*(L:ℝ)^2+(164/1000)*L*((L:ℝ)-c)-
    ShortSupplyProfile20258.kappa*c*((N:ℝ)-R)+((N:ℝ)-R)^2/2 ≤
    (687/100)*N+(923/100+k)*L-(1077/100-k-w)*c-Width N L R+((N:ℝ)-R)/2+83+e

theorem harmonic {L : ℕ} (lim : L≤1050) : Harmonic L≤763/100 := by
  have t := RootHeight20258.harmonic_tangent L 1024 (by decide)
  have h := HarmonicSharp39.actual_harmonic_tight 1023 10 (by decide)
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at t h
  linarith only [h,t,show (L:ℝ)≤1050 by exact_mod_cast lim]

theorem medium {L : ℕ} (lim : L≤790) : Harmonic L≤726/100 := by
  have h := Dual1310Harmonic.bound 790 7260 lim (by decide +kernel)
  linarith only [h]

theorem narrow {L : ℕ} (lim : L≤500) : Harmonic L≤680/100 := by
  have h := Dual1310Harmonic.bound 500 6800 lim (by decide +kernel)
  linarith only [h]

/-- Charge the first m steps by their two endpoints and all larger
steps by their common root. The split keeps the sign of the mixed term. -/
theorem early {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 1000≤N) (hi : N<1050) (g : Start N c L R F P T) {m : ℕ} {z p : ℝ}
    (gap : p=0 ∨ (JointEven.Saving m p ∧ ¬ExclusiveExterior.EvenRoot F c))
    (spec : FocalExterior.Spec m z) (steps : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S≤m)
    (small : L≤1050) (coef : Harmonic L≤763/100) :
    (z≤129/200 → 0≤p → (23359/80000)*(L:ℝ)^2-(129/200)*L*((N:ℝ)-R)+((N:ℝ)-R)^2/2 ≤
      (884/100)*N+(3042/100)*L+477+(Omitted N c F).card+FocalExterior.extra m (Width N L R)) ∧
    (L≤790 → z≤129/200 → 2≤ExclusiveSquare.rebate z → (23359/80000)*(L:ℝ)^2-(129/200)*L*((N:ℝ)-R)+((N:ℝ)-R)^2/2 ≤
      (837/100)*N+(1140/100)*L+280+(Omitted N c F).card+FocalExterior.extra m (Width N L R)) ∧
    (L≤790 → z≤129/200 → 2≤ExclusiveSquare.rebate z → L<R →
      (23359/80000)*(L:ℝ)^2-(129/200)*L*((N:ℝ)-R)+((N:ℝ)-R)^2/2 ≤
      (687/100)*N+(755/100)*L+Width N L R/2+280+(Omitted N c F).card+FocalExterior.extra m (Width N L R)) ∧
    (L<R → L≤790 → 1000*L<485*N → 110≤R-c-1 → VisibleSquare.Gate N L ((N:ℝ)-R) c z p ((Omitted N c F).card+FocalExterior.extra m (Width N L R))) := by
  let G := GenericRecovery291012.Readded N 12 F (c:ℤ)
  have sub : G⊆F := Finset.sdiff_subset
  have hG := ProfileCount67702.readded_legal g
  have hs := GenericRecovery291012.actual_retained_subset_readded N 12 F (c:ℤ)
  have sm := ReaddedShort67702.actual_small_twoend g.root_mem g.root_left g.left_right
    g.right_ground hG (hs g.right_member) g.right_avoids g.right_lower
    (hs g.left_member) g.left_avoids g.left_upper (by
      intro S hS
      obtain ⟨mem,_,sz⟩ := actual_small_AP_member hS
      by_contra miss
      have := VisibleRoot.actual_omitter_size lo (by omega) g.legal g.near_card g.root (sub mem) miss
      omega)
  have smallR : ((SmallAP G).card:ℝ)≤2*(N:ℝ)+ (-(N:ℝ)/2-(L:ℝ)/2-Width N L R+c+1) := by
    dsimp only [Width]
    linarith only [sm]
  have hm := fun S hS => actual_EX_endpoints hG g.root_left (hs g.right_member) g.right_lower
    (ProfileCount67702.readded_outside g) (S:=S) hS
  have legal : Legal (Ground N) (EX (PreparedAP G c L) R) :=
    ⟨fun S hS => hG.1 S (hm S hS).1,fun S hS T hT => hG.2 S (hm S hS).1 T (hm T hT).1⟩
  let A := EX (PreparedAP G c L) R
  let U := A.filter (fun S => Step S≤m)
  let V := A.filter (fun S => ¬Step S≤m)
  have su : U⊆A := Finset.filter_subset _ _
  have sv : V⊆A := Finset.filter_subset _ _
  have loc {H} (inc : H⊆A) : Legal (Ground N) H :=
    ⟨fun S hs => legal.1 S (inc hs),fun S hs T ht => legal.2 S (inc hs) T (inc ht)⟩
  have u := FocalExterior.head m z spec (Nat.zero_le L) (.inl rfl)
    (fun S hs _ => le_trans (by norm_num : ((0:ℕ):ℤ)≤1)
      ((mem_ground N _).mp (legal.1 S (su hs) (low_spec (isAP_nonempty (hm S (su hs)).2.1)).1)).1) g.right_ground (loc su)
    (fun S hs => (hm S (su hs)).2.1)
    (fun S hs => Finset.mem_Icc.mpr ⟨(hm S (su hs)).2.2.2.1,(Finset.mem_filter.mp hs).2⟩)
    (fun S hs => (hm S (su hs)).2.2.2.2)
  have rootV (S) (hs : S∈V) : (c:ℤ)∈S := by
    obtain ⟨mem,ap,_⟩ := hm S (sv hs)
    by_contra miss
    exact (Finset.mem_filter.mp hs).2 (steps S (sub mem) ap miss)
  have v := FocalExterior.tail m z spec (p:=0) (.inl rfl)
    g.root_mem g.right_ground (loc sv)
    (fun S hs => (hm S (sv hs)).2.1) (by
      intro S hs
      obtain ⟨mem,ap,_⟩ := hm S (sv hs)
      by_contra miss
      exact (Finset.mem_filter.mp hs).2 (steps S (sub mem) ap miss))
    (fun _ hs => Nat.lt_of_not_ge (Finset.mem_filter.mp hs).2)
    (fun S hs => ⟨(actual_prepared_AP_member (Finset.mem_filter.mp (sv hs)).1).2.2.2.1,
      (hm S (sv hs)).2.2.2.2.2⟩)
  have part : (U.card:ℝ)+V.card=A.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=A) (fun S => Step S≤m)
  let adj := (129/200-z)*((c:ℝ)-L)*((N:ℝ)-R)+(c:ℝ)*(Harmonic (max c 70)-1-ExclusiveSquare.rebate z)+Width N L R+2+FocalExterior.extra m (Width N L R)
  have hex : (A.card:ℝ) ≤
      (129/200:ℝ)*L*((N:ℝ)-R)+Width N L R*Harmonic N+N-
      (1:ℝ)*N-Harmonic N*Width N L R+adj := by
    simp only [Nat.cast_zero,zero_mul,zero_div,add_zero] at u
    dsimp only [Width,adj]
    linarith only [u,v,part]
  have mem := (mem_ground N (c:ℤ)).mp g.root_mem
  have ok := PairedMiddle.broad (by omega : 1≤c) g.root_left.le (by omega) coef
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have cu := Nat.cast_nonneg (α:=ℝ) c
  have lu := Nat.cast_nonneg (α:=ℝ) L
  have fee : Dual1310Prepare.fee L c≤420 := by unfold Dual1310Prepare.fee; split <;> norm_num
  constructor
  · intro matchZ _posP
    have raw := Dual1310Prepare.raw ok g (by omega : 19≤N) (by omega) (u:=0) (by rw [mul_zero]; exact Nat.cast_nonneg _) (by norm_num) (δ:=0) (.inl rfl) smallR hex
    have harm := harmonic (show max c 70≤1050 by have := g.root_left; omega)
    have hl := mul_le_mul_of_nonneg_right coef lu
    have cost := mul_le_mul_of_nonneg_left harm cu
    have lb := sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast g.right_ground)
    have lc := sub_nonneg.mpr (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
    have save : 0≤ExclusiveSquare.rebate z := by unfold ExclusiveSquare.rebate; split_ifs <;> norm_num
    dsimp only [Recovery208.WidthProfile,GeometryCost,Width,adj] at raw ⊢
    linarith only [raw,hl,cost,lu,cu,nn,fee,mul_nonneg cu save,mul_nonneg lu lc,
      mul_nonneg (sub_nonneg.mpr matchZ) (mul_nonneg lc lb)]
  constructor
  · intro lim matchZ gain
    have raw := VisiblePrepare.raw lim g (by omega : 19≤N) hi (u:=0) (by rw [mul_zero]; exact Nat.cast_nonneg _) (by norm_num) (δ:=0) (.inl rfl) smallR hex
    have harm := medium (show max c 70≤790 by have := g.root_left; omega)
    have hl := mul_le_mul_of_nonneg_right (medium lim) lu
    have cost := mul_le_mul_of_nonneg_left harm cu
    have lb := sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast g.right_ground)
    have lc := sub_nonneg.mpr (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
    have save := mul_le_mul_of_nonneg_left gain cu
    dsimp only [Recovery208.WidthProfile,GeometryCost,Width,adj] at raw ⊢
    have credit := mul_le_mul_of_nonneg_right (CrowdedMoment.all c) cu
    have boost := mul_nonneg cu lc
    have rc : (c:ℝ)≤R := by exact_mod_cast g.root_left.le.trans g.left_right
    linarith only [raw,hl,cost,lu,cu,nn,lc,rc,credit,boost,save,
      sq_nonneg ((L:ℝ)-c-32),mul_nonneg (sub_nonneg.mpr matchZ) (mul_nonneg lc lb)]
  constructor
  · intro lim matchZ gain lt
    have raw := VisiblePrepare.raw lim g (by omega : 19≤N) hi (u:=0)
      (by rw [mul_zero]; exact Nat.cast_nonneg _) (by norm_num)
      (δ:=VisiblePrepare.adjust N L c (3/2+((L:ℝ)-c)/12)) (.inr ⟨lt,.inr rfl⟩) smallR hex
    have harm := medium (show max c 70≤790 by have := g.root_left; omega)
    have hl := mul_le_mul_of_nonneg_right (medium lim) lu
    have cost := mul_le_mul_of_nonneg_left harm cu
    have lb := sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast g.right_ground)
    have lc := sub_nonneg.mpr (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
    have save := mul_le_mul_of_nonneg_left gain cu
    dsimp only [VisiblePrepare.adjust,Recovery208.WidthProfile,GeometryCost,Width,adj] at raw ⊢
    have credit := mul_le_mul_of_nonneg_right (CrowdedMoment.all c) cu
    linarith only [raw,hl,cost,lu,cu,nn,lc,credit,mul_nonneg cu lc,save,
      sq_nonneg ((L:ℝ)-c-26),mul_nonneg (sub_nonneg.mpr matchZ) (mul_nonneg lc lb)]
  intro lt lim slim wide
  have lowRoom : 500≤N-c := by have := g.root_left; omega
  have room : 1024*(48/100:ℝ)≤((N-c+1:ℕ):ℝ) := by
    have h : (500:ℝ)≤((N-c+1:ℕ):ℝ) := by exact_mod_cast (show 500≤N-c+1 by omega)
    linarith only [h]
  have tail := JointEven.exterior (m:=m) (p:=p) (by
    rcases gap with e|⟨a,h⟩
    · exact Or.inl e
    · exact Or.inr ⟨a,fun S hs hh => h ⟨S,sub (hm S (sv hs)).1,(hm S (sv hs)).2.1,hh,rootV S hs⟩⟩)
    g.root_mem (g.root_left.trans_le g.left_right) g.right_ground (by omega) wide (loc sv)
    (fun S hs => (hm S (sv hs)).2.1) (by
      intro S hs
      obtain ⟨mem,ap,_⟩ := hm S (sv hs)
      by_contra miss
      exact (Finset.mem_filter.mp hs).2 (steps S (sub mem) ap miss))
    (fun _ hs => Nat.lt_of_not_ge (Finset.mem_filter.mp hs).2)
    (fun S hs => ⟨(actual_prepared_AP_member (Finset.mem_filter.mp (sv hs)).1).2.2.2.1,
      (hm S (sv hs)).2.2.2.2.2⟩)
  have span := Dual1310Window.short_window spec (show R-c-1<N-c by have := g.root_left; have := g.right_ground;omega)
    (by omega) (by omega)
  rw [Nat.cast_sub (by omega : c≤N),Nat.cast_sub (by have := g.root_left;omega : 1≤R-c),
    Nat.cast_sub (g.root_left.trans_le g.left_right).le,Nat.cast_one] at span
  let adj' := (129/200-z)*((c:ℝ)-L)*((N:ℝ)-R)-p*c*((N:ℝ)-R)+(c:ℝ)*(316/100-ExclusiveSquare.rebate z+Dual1310Window.loss p)+Width N L R+2+FocalExterior.extra m (Width N L R)
  have hex' : (A.card:ℝ) ≤
      (129/200:ℝ)*L*((N:ℝ)-R)+Width N L R*Harmonic N+N-
        (1:ℝ)*N-Harmonic N*Width N L R+adj' := by
    simp only [Nat.cast_zero,zero_mul,zero_div,add_zero] at u
    dsimp only [Width,adj']
    linarith only [u,tail,part,mul_le_mul_of_nonneg_left span cu]
  have raw := VisiblePrepare.raw lim g (by omega : 19≤N) hi room (by norm_num)
    (δ:=VisiblePrepare.adjust N L c (3/2+((L:ℝ)-c)/12)) (.inr ⟨lt,.inr rfl⟩) smallR hex'
  have tight := Dual1310Harmonic.bound 508 6820 (show L≤508 by omega) (by decide +kernel)
  have hl := mul_le_mul_of_nonneg_right tight lu
  have rc : (c:ℝ)≤R := by exact_mod_cast g.root_left.le.trans g.left_right
  dsimp only [VisibleSquare.Gate,VisiblePrepare.adjust,Recovery208.WidthProfile,GeometryCost,Width,adj'] at raw ⊢
  have credit := mul_le_mul_of_nonneg_right (CrowdedMoment.early (c:=c) (by have := g.root_left; omega)) cu
  linarith only [raw,hl,lu,cu,nn,rc,credit]

/-- With one intervening step the last endpoint has no nonunit class. -/
def bonus (c L : ℕ) : ℝ := if L=c+1 then 7/12*(c:ℝ) else 0

theorem bonus_nonneg (c L : ℕ) : 0≤bonus c L := by
  unfold bonus; split <;> positivity

theorem profile {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 1000≤N) (hi : N<1050) (g : Start N c L R F P T) (lt : L<R) (unit : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S=1)
    {k u : ℝ} (room : 1024*u≤((N-c+1:ℕ):ℝ)) (cap : u≤1)
    (coef : Harmonic L≤k) (ok : L≤790) :
    ∀ {d j y : ℝ}, j≤CrowdedMoment.credit c → (d=k ∧ y=0) ∨ (d=360/100 ∧ 600≤N-c ∧ y=129/200) →
      Gates N c L R k (-1-u+d-k-j) ((Omitted N c F).card-y*((N:ℝ)-R)-bonus c L) := by
  intro d j y credit mode
  let G := GenericRecovery291012.Readded N 12 F (c:ℤ)
  have sub : G⊆F := Finset.sdiff_subset
  have hG := ProfileCount67702.readded_legal g
  have hs := GenericRecovery291012.actual_retained_subset_readded N 12 F (c:ℤ)
  have sm := ReaddedShort67702.actual_small_twoend g.root_mem g.root_left g.left_right
    g.right_ground hG (hs g.right_member) g.right_avoids g.right_lower
    (hs g.left_member) g.left_avoids g.left_upper (by
      intro S hS
      obtain ⟨mem,_,sz⟩ := actual_small_AP_member hS
      by_contra miss
      have := VisibleRoot.actual_omitter_size lo (by omega) g.legal g.near_card g.root (sub mem) miss
      omega)
  have smallR : ((SmallAP G).card:ℝ)≤2*(N:ℝ)+ (-(N:ℝ)/2-(L:ℝ)/2-Width N L R+c+1) := by
    dsimp only [Width]
    linarith only [sm]
  have hm := fun S hS => actual_EX_endpoints hG g.root_left (hs g.right_member) g.right_lower
    (ProfileCount67702.readded_outside g) (S:=S) hS
  have legal : Legal (Ground N) (EX (PreparedAP G c L) R) :=
    ⟨fun S hS => hG.1 S (hm S hS).1,fun S hS T hT => hG.2 S (hm S hS).1 T (hm T hT).1⟩
  let A := EX (PreparedAP G c L) R
  have through (S) (hS : S∈A) : (c:ℤ)∈S := by
    obtain ⟨m,ap,_,big,_,_⟩ := hm S hS
    by_contra miss
    have one := unit S (sub m) ap miss
    omega
  have ends (S) (hS : S∈A) : Low S≠(c:ℤ) ∧ (R:ℤ)≤High S :=
    ⟨(actual_prepared_AP_member (Finset.mem_filter.mp hS).1).2.2.2.1,(hm S hS).2.2.2.2.2⟩
  have ex : (A.card:ℝ)≤(129/200:ℝ)*c*((N:ℝ)-R)+(c:ℝ)*(d-1)-y*((N:ℝ)-R) := by
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,room',rfl⟩
    · have harm := (harmonic_mono g.root_left.le).trans coef
      have cost := mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) c)
      have ext := FibreExterior.total g.root_mem g.right_ground legal (fun S hS => (hm S hS).2.1)
        through (fun S hS => (hm S hS).2.2.2.1) ends
      dsimp only [A]
      linarith only [ext,cost]
    · have cr := g.root_left.trans_le g.left_right
      have ext := VisibleExterior.exterior (m:=1) g.root_mem cr
        g.right_ground (by omega) legal (fun S hS => (hm S hS).2.1) through
        (fun S hS => (hm S hS).2.2.2.1) ends
      have r := g.right_ground
      have w := CrowdedDivisor.window (by omega : R-c-1<N-c) room' (by omega)
      rw [Nat.cast_sub (by omega : c≤N),Nat.cast_sub (by omega : 1≤R-c),
        Nat.cast_sub cr.le,Nat.cast_one] at w
      have pos : 1≤c := by have := (mem_ground N _).mp g.root_mem; omega
      have price := ext.trans (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _))
      rw [Nat.cast_sub pos,Nat.cast_one] at price
      dsimp only [A]
      linarith only [price]
  dsimp only [A] at ex
  let adj := (129/200:ℝ)*((c:ℝ)-L)*((N:ℝ)-R)+(c:ℝ)*(d-1)-y*((N:ℝ)-R)
  have hex : ((EX (PreparedAP G c L) R).card:ℝ) ≤
      (129/200:ℝ)*L*((N:ℝ)-R)+Width N L R*Harmonic N+N-
      (1:ℝ)*N-Harmonic N*Width N L R+adj := by
    dsimp only [Width,adj]
    linarith only [ex]
  let fee : ℝ := if L=c+1 then 1 else 3/2+((L:ℝ)-c)/12
  have pay : (c:ℝ)*fee+bonus c L = c*(3/2+((L:ℝ)-c)/12) := by
    by_cases one : L=c+1
    · simp [fee,bonus,one]
      ring
    simp [fee,bonus,one]
  have raw := VisiblePrepare.raw ok g (by omega : 19≤N) hi room cap
    (δ:=VisiblePrepare.adjust N L c fee) (.inr ⟨lt,by
      by_cases one : L=c+1
      · exact .inl ⟨one,by rw [show fee=1 from ite_eq_left one]⟩
      exact .inr (by rw [show fee=_ from ite_eq_right one])⟩) smallR hex
  have hl := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg (α:=ℝ) L)
  dsimp only [Gates,VisiblePrepare.adjust,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,
    Recovery208.WidthProfile,GeometryCost,Width,adj] at raw ⊢
  linarith only [raw,hl,pay,mul_le_mul_of_nonneg_right credit (Nat.cast_nonneg (α:=ℝ) c),sq_nonneg ((L:ℝ)-c),show (c:ℝ)≤L by exact_mod_cast g.root_left.le,Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) N]

#print axioms early
#print axioms profile
end
end JSP233.VisibleProfile
