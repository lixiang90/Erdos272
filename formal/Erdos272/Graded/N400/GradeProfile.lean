module

public import Erdos272.Graded.N400.GradeRoot
public import Erdos272.Graded.N400.GradeHead
public import Erdos272.Graded.N400.GradeSquare
import all Erdos272.Arithmetic.N724.FlankDivisor
public import Erdos272.Arithmetic.N724.FlankDivisor
public import Erdos272.Retention.N712.GapCoreExterior
public import Erdos272.Counting.N712.GapCoreMoment
public import Erdos272.Retention.N1000.VisibleProfile
public import Erdos272.Retention.N1310.Dual1310Exterior
public import Erdos272.Retention.N1310.Dual1310Prepare
public import Erdos272.Retention.N1700.FocalTailSteps
public import Erdos272.Arithmetic.N712.GapCoreSquare
public import Erdos272.Retention.N707.PrefixPrepare
public import Erdos272.Retention.N1000.VisibleExterior
public import Erdos272.Arithmetic.N1050.CrowdedDivisor
public import Erdos272.Retention.N1120.JointEven

@[expose] public section
namespace JSP233.GradeProfile
open StarCompletion APGeometry APCount41 APPrepare49 PreparedClasses50
open HarmonicAbel29 LocalRecovery208 CovarianceFamily214 RootModel291012
open scoped Classical
noncomputable section
set_option autoImplicit false
open GapCoreMoment (HighSteps)
open VisibleProfile (harmonic medium)
set_option maxHeartbeats 2100000

open FlankDivisor in
/-- When the left endpoint of the divisor interval is below 86, its
separate rounding bound yields an additional 56/100 per root position. -/
private theorem window {a b m : ℕ} {z : ℝ} (spec : FocalExterior.Spec m z)
    (ab : a<b) (lo : 211≤b) (hi : b<736) :
    Dual1310Divisor.total m b-Dual1310Divisor.total m a ≤
      (129/200-z-12/10000)*((b:ℝ)-a-1)+316/100-gain z-
        (if m=11 ∧ a<86 then 56/100 else 0) := by
  have test {d l h : ℕ} (m1 : 1≤m ∧ m≤11) (floor : checkAt a m d l h=true)
      (ceil : (211≤b → tail b m+100000*h≤d*b))
      (norm : (d:ℝ)≤100000000*(129/200-z-12/10000) ∧
        d+100000*(l:ℝ)+2560000≤100000*h+100000000*(316/100-gain z-
          (if m=11 ∧ a<86 then 56/100 else 0))) :
      Dual1310Divisor.total m b-Dual1310Divisor.total m a ≤
        (129/200-z-12/10000)*((b:ℝ)-a-1)+316/100-gain z-
          (if m=11 ∧ a<86 then 56/100 else 0) := by
    have lft : (d:ℝ)*a≤tail a m+100000*l := by exact_mod_cast (of_decide_eq_true floor).1
    have rgt : (tail b m:ℝ)+100000*h≤d*b := by exact_mod_cast ceil lo
    have diff : (a:ℝ)+1≤b := by exact_mod_cast ab
    have slope := mul_le_mul_of_nonneg_right norm.1 (show 0≤(b:ℝ)-a-1 by linarith only [diff])
    linarith only [norm.2,slope,lft,rgt,(rounded a (exact_tail m a m1.1 m1.2 (by omega)) (by omega)).1,
      (rounded b (exact_tail m b m1.1 m1.2 hi) (by omega)).2]
  have x := valid a (by omega)
  have y := valid b hi
  rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact test (by decide) x.1 (of_decide_eq_true y.1).2 (by norm_num [gain])
  · exact test (by decide) x.2.1 (of_decide_eq_true y.2.1).2 (by norm_num [gain])
  · exact test (by decide) x.2.2.1 (of_decide_eq_true y.2.2.1).2 (by norm_num [gain])
  · exact test (by decide) x.2.2.2.1 (of_decide_eq_true y.2.2.2.1).2 (by norm_num [gain])
  · exact test (by decide) x.2.2.2.2.1 (of_decide_eq_true y.2.2.2.2.1).2 (by norm_num [gain])
  have ceil := (of_decide_eq_true y.2.2.2.2.2).2
  by_cases tiny : a<86
  · have table : (List.range 86).all (fun n => checkAt n 11 8576780 1884 1883)=true := by decide +kernel
    exact test (by decide) (List.all_eq_true.mp table a (List.mem_range.mpr tiny)) ceil (by norm_num [gain,tiny])
  exact test (by decide) x.2.2.2.2.2 ceil (by norm_num [gain,tiny])

theorem early {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 580≤N) (hi : N<699) (g : Start N c L R F P T)
    (big : ∀ S∈F,(c:ℤ)∉S → 52≤S.card) {m : ℕ} {z p u3 : ℝ}
    (gap : p=0 ∨ (JointEven.Saving m p ∧ ¬ExclusiveExterior.EvenRoot F c))
    (alt : u3=0 ∨ (ReachExterior.Third m p u3 ∧ ¬ReachHead.TripleRoot F c))
    (spec : FocalExterior.Spec m z)
    (small : L≤1050) (coef : Harmonic L≤763/100) :
    (z≤129/200 → 0≤p → (23359/80000)*(L:ℝ)^2-(129/200)*L*((N:ℝ)-R)+((N:ℝ)-R)^2/2 ≤
      (884/100)*N+(3042/100)*L+477+(Omitted N c F).card+(HighSteps F c m).card+FocalExterior.extra m (Width N L R)) ∧
    (L≤680 → z≤129/200 → 2≤ExclusiveSquare.rebate z → (23359/80000)*(L:ℝ)^2-(129/200)*L*((N:ℝ)-R)+((N:ℝ)-R)^2/2 ≤
      (750/100)*N+(if (L≤436 ∧ 257≤N-c) then 662/100 else if L≤436 then 742/100 else 781/100)*L+Width N L R/2+196+(Omitted N c F).card+(HighSteps F c m).card+FocalExterior.extra m (Width N L R)) ∧
    ((L≤436 ∧ 211≤N-c) → m=11 → p=0 → u3=0 →
      (23359/80000)*(L:ℝ)^2-(129/200)*L*((N:ℝ)-R)+((N:ℝ)-R)^2/2 ≤
        (750/100)*N+(if 257≤N-c then 315/100 else 370/100)*L+Width N L R/2+290-657/1000*((N:ℝ)-R)+(Omitted N c F).card+(HighSteps F c m).card+FocalExterior.extra m (Width N L R) ∧
      (L<R → (23359/80000)*(L:ℝ)^2-(129/200)*L*((N:ℝ)-R)+((N:ℝ)-R)^2/2 ≤
        (650/100)*N+(if 257≤N-c then -(1/25) else 1/2)*L+Width N L R/2+230-657/1000*((N:ℝ)-R)+(Omitted N c F).card+(HighSteps F c m).card+FocalExterior.extra m (Width N L R))) ∧
    (L<R → 1000*L<525*N → (86≤R-c-1 ∨ (p=0 ∧ u3=0)) →
      GradeSquare.Gate N L ((N:ℝ)-R) c z p u3 ((Omitted N c F).card+(HighSteps F c m).card+FocalExterior.extra m (Width N L R)-
        (if m=11 ∧ R-c-1<86 then (56:ℝ)/100*c else 0)-
        (if m=11 then 657/1000*((N:ℝ)-R) else 0)-12/10000*c*((N:ℝ)-R))) := by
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
      have := big S (sub mem) miss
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
  let V := A.filter (fun S => ¬Step S≤m ∧ (c:ℤ)∈S)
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
  have rootV (S) (hs : S∈V) : (c:ℤ)∈S := (Finset.mem_filter.mp hs).2.2
  have v := FocalExterior.tail m z spec (p:=0) (.inl rfl)
    g.root_mem g.right_ground (loc sv)
    (fun S hs => (hm S (sv hs)).2.1) rootV
    (fun _ hs => Nat.lt_of_not_ge (Finset.mem_filter.mp hs).2.1)
    (fun S hs => ⟨(actual_prepared_AP_member (Finset.mem_filter.mp (sv hs)).1).2.2.2.1,
      (hm S (sv hs)).2.2.2.2.2⟩)
  have part : (A.card:ℝ)≤(U.card:ℝ)+V.card+(HighSteps F c m).card := by
    let X := A.filter (fun S => ¬Step S≤m)
    have inc : X⊆V ∪ HighSteps F c m := by
      intro S hs
      obtain ⟨mem,d⟩ := Finset.mem_filter.mp hs
      by_cases h : (c:ℤ)∈S
      · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨mem,d,h⟩))
      obtain ⟨a,ap,_⟩ := hm S mem
      exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sub a,ap⟩,h⟩,d⟩))
    have total : U.card+X.card=A.card := Finset.card_filter_add_card_filter_not _
    have le := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
    exact_mod_cast (show A.card≤U.card+V.card+(HighSteps F c m).card by omega)
  let adj := (129/200-z)*((c:ℝ)-L)*((N:ℝ)-R)+(c:ℝ)*(Harmonic (max c 70)-1-ExclusiveSquare.rebate z)+Width N L R+2+FocalExterior.extra m (Width N L R)+(HighSteps F c m).card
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
    let t : ℝ := if (L≤436 ∧ 257≤N-c) then 54/100 else 0
    have gain' : PrefixPrepare.Savings (N-c+1) t := by
      unfold t
      split
      · exact .inr (.inl ⟨by have := g.root_left; omega,rfl⟩)
      · exact .inl rfl
    have raw := PrefixPrepare.raw lim g (by omega : 19≤N) (by omega) gain' (by unfold t; split <;> norm_num) (δ:=0) (.inl rfl) (p0:=0) (i:=0) (.inl rfl) (.inl rfl) smallR hex
    let v : ℝ := if L≤436 then 6710/1000 else 7110/1000
    have pair : Harmonic (max c 70)≤v ∧ Harmonic L≤v := by
      unfold v
      split
      · exact ⟨Dual1310Harmonic.bound 448 6710 (by have := g.root_left;omega) (by decide +kernel),
          Dual1310Harmonic.bound 448 6710 (by omega) (by decide +kernel)⟩
      · exact ⟨Dual1310Harmonic.bound 680 7110 (by have := g.root_left;omega) (by decide +kernel),
          Dual1310Harmonic.bound 680 7110 lim (by decide +kernel)⟩
    have harm := pair.1
    have hl := mul_le_mul_of_nonneg_right pair.2 lu
    have cost := mul_le_mul_of_nonneg_left harm cu
    have lb := sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast g.right_ground)
    have lc := sub_nonneg.mpr (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
    have save := mul_le_mul_of_nonneg_left gain cu
    dsimp only [Recovery208.WidthProfile,GeometryCost,Width,adj] at raw ⊢
    have credit := mul_le_mul_of_nonneg_right (CrowdedMoment.all c) cu
    have boost := mul_nonneg cu lc
    have rc : (c:ℝ)≤R := by exact_mod_cast g.root_left.le.trans g.left_right
    unfold v at hl cost
    unfold t at raw
    split_ifs at hl cost raw ⊢ <;> try omega
    all_goals
      linarith only [raw,hl,cost,lu,cu,nn,lc,rc,credit,boost,save,
      sq_nonneg ((L:ℝ)-c-23),mul_nonneg (sub_nonneg.mpr matchZ) (mul_nonneg lc lb)]
  by_cases enough : (L≤436 ∧ 211≤N-c) ∧ (86≤R-c-1 ∨ (p=0 ∧ u3=0))
  swap
  · constructor
    · intro l _ hp hu
      exact (enough ⟨l,.inr ⟨hp,hu⟩⟩).elim
    · intro _ slim wide
      exact (enough ⟨by have := g.root_left; omega,wide⟩).elim
  obtain ⟨lim,wide⟩ := enough
  have uh := ChainHead.head m z spec (Nat.zero_le L) (.inl rfl)
    (fun S hs _ => le_trans (by norm_num : ((0:ℕ):ℤ)≤1)
      ((mem_ground N _).mp (legal.1 S (su hs) (low_spec (isAP_nonempty (hm S (su hs)).2.1)).1)).1) (Nat.zero_le L) (.inl rfl)
    (fun S hs _ => le_trans (by norm_num : ((0:ℕ):ℤ)≤1)
      ((mem_ground N _).mp (legal.1 S (su hs) (low_spec (isAP_nonempty (hm S (su hs)).2.1)).1)).1)
    g.right_ground (loc su)
    (fun S hs => (hm S (su hs)).2.1)
    (fun S hs => Finset.mem_Icc.mpr ⟨(hm S (su hs)).2.2.2.1,(Finset.mem_filter.mp hs).2⟩)
    (fun S hs => (hm S (su hs)).2.2.2.2)
  have tail : (V.card:ℝ)+(p+u3)*c*((N:ℝ)-R) ≤ c*(Dual1310Divisor.total m (N-c)-
      Dual1310Divisor.total m (R-c-1)+ReachExterior.tax p u3) := by
    rcases wide with wide|⟨rfl,rfl⟩
    · exact GapCoreExterior.exterior (m:=m) (p:=p) (y:=u3) (by
        rcases gap with e|⟨a,h⟩
        · exact Or.inl e
        · exact Or.inr ⟨a,fun S hs hh => h ⟨S,sub (hm S (sv hs)).1,(hm S (sv hs)).2.1,hh,rootV S hs⟩⟩) (by
        rcases alt with e|⟨a,h⟩
        · exact Or.inl e
        · exact Or.inr ⟨a,fun S hs hh => h ⟨S,sub (hm S (sv hs)).1,(hm S (sv hs)).2.1,hh,rootV S hs⟩⟩)
        g.root_mem (g.root_left.trans_le g.left_right) g.right_ground (by omega) wide (loc sv)
        (fun S hs => (hm S (sv hs)).2.1) rootV
        (fun _ hs => Nat.lt_of_not_ge (Finset.mem_filter.mp hs).2.1)
        (fun S hs => ⟨(actual_prepared_AP_member (Finset.mem_filter.mp (sv hs)).1).2.2.2.1,
          (hm S (sv hs)).2.2.2.2.2⟩)
    have capV := VisibleExterior.exterior (m:=m)
      g.root_mem (g.root_left.trans_le g.left_right) g.right_ground (by omega) (loc sv)
      (fun S hs => (hm S (sv hs)).2.1) rootV
      (fun _ hs => Nat.lt_of_not_ge (Finset.mem_filter.mp hs).2.1)
      (fun S hs => ⟨(actual_prepared_AP_member (Finset.mem_filter.mp (sv hs)).1).2.2.2.1,
        (hm S (sv hs)).2.2.2.2.2⟩)
    have nonneg : 0≤Dual1310Divisor.total m (N-c)-Dual1310Divisor.total m (R-c-1) := by
      apply sub_nonneg.mpr
      unfold Dual1310Divisor.total
      apply Finset.sum_le_sum
      intro d hd
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_div_right (by have := g.right_ground;omega))) (by positivity)
    norm_num [ReachExterior.tax,Dual1310Window.loss]
    exact capV.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) nonneg)
  have dim : R-c-1<N-c := by have := g.root_left; have := g.right_ground; omega
  have z11 (e : m=11) : z=85758209/153679680 := by
    rcases spec with g|g|g|g|g|g <;> first | exact g.2 | exfalso; have := g.1; omega
  have span := window spec dim (by have := g.root_left;omega) (by omega)
  rw [Nat.cast_sub (by omega : c≤N),Nat.cast_sub (by have := g.root_left; have := g.left_right; omega : 1≤R-c),
    Nat.cast_sub (g.root_left.trans_le g.left_right).le,Nat.cast_one] at span
  let saving : ℝ := if m=11 then 657/1000*((N:ℝ)-R) else 0

  have Head : (U.card:ℝ)+saving ≤ z*L*((N:ℝ)-R)+ChainHead.factor z*Width N L R+2+
      FocalExterior.extra m (Width N L R) := by
    unfold saving Width
    split
    · rename_i h
      by_cases endN : R=N
      · simpa [endN,Width] using uh
      have aim := z11 h
      have new := GradeHead.bound (N:=N) (L:=L) (R:=R) (by have := g.root_left; omega) g.left_right
        (by have := g.right_ground; omega) hi (loc su)
        (fun S hs => (hm S (su hs)).2.1)
        (fun S hs => Finset.mem_Icc.mpr ⟨(hm S (su hs)).2.2.2.1,(Finset.mem_filter.mp hs).2.trans h.le⟩)
        (fun S hs => (hm S (su hs)).2.2.2.2)
      norm_num [aim,h,ChainHead.factor,FocalExterior.extra]
      linarith only [new,lu]
    simpa only [Nat.cast_zero,zero_mul,zero_div,add_zero] using uh
  have pos : 0≤saving := by
    unfold saving
    split
    · have nb : 0≤(N:ℝ)-R := sub_nonneg.mpr (by exact_mod_cast g.right_ground)
      positivity
    exact le_rfl

  let adj' := (129/200-z)*((c:ℝ)-L)*((N:ℝ)-R)-(p+u3)*c*((N:ℝ)-R)+(c:ℝ)*(316/100-FlankDivisor.gain z+ReachExterior.tax p u3)+ChainHead.factor z*Width N L R+2+FocalExterior.extra m (Width N L R)+(HighSteps F c m).card
        - (if m=11 ∧ R-c-1<86 then 56/100 else 0)*(c:ℝ)-12/10000*c*((N:ℝ)-R)-saving
  have bonus := mul_nonneg (show (0:ℝ)≤(if m=11 ∧ R-c-1<86 then 56/100 else 0) by split_ifs <;> norm_num) cu
  have hex' : (A.card:ℝ) ≤
      (129/200:ℝ)*L*((N:ℝ)-R)+Width N L R*Harmonic N+N-
        (1:ℝ)*N-Harmonic N*Width N L R+adj' := by
    dsimp only [Width,adj']
    dsimp only [Width] at Head
    linarith only [Head,tail,part,mul_le_mul_of_nonneg_left span cu]
  constructor
  · intro _ step hp hu
    have save : PrefixPrepare.Savings (N-c+1) (if 257≤N-c then 54/100 else 0) := by
      split
      · exact .inr (.inl ⟨by omega,rfl⟩)
      exact .inl rfl
    have hl := mul_le_mul_of_nonneg_right (Dual1310Harmonic.bound 436 6710 lim.1 (by decide +kernel)) lu
    have lb := sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast g.right_ground)
    have lc := sub_nonneg.mpr (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
    have credit := mul_le_mul_of_nonneg_right (CrowdedMoment.early (c:=c) (by have := g.root_left;omega)) cu
    have rc : (c:ℝ)≤R := by exact_mod_cast g.root_left.le.trans g.left_right
    have aim := z11 step
    have refundHead : saving=657/1000*((N:ℝ)-R) := ite_eq_left step
    constructor
    · have raw := PrefixPrepare.raw (by omega) g (by omega : 19≤N) (by omega) save (by split <;> norm_num) (δ:=0) (.inl rfl)
        (p0:=0) (i:=0) (.inl rfl) (.inl rfl) smallR hex'
      dsimp only [Recovery208.WidthProfile,GeometryCost,Width,adj'] at raw ⊢
      norm_num [aim,hp,hu,FlankDivisor.gain,ChainHead.factor,ReachExterior.tax,Dual1310Window.loss] at raw bonus
      by_cases free : 257≤N-c <;> simp only [free,ite_true,ite_false] at raw ⊢ <;> linarith only [raw,hl,lu,cu,nn,lc,rc,credit,bonus,refundHead,mul_nonneg cu lb,mul_nonneg cu lc,mul_nonneg lc lb,sq_nonneg ((L:ℝ)-c-33)]
    intro lt
    have raw := PrefixPrepare.raw (by omega) g (by omega : 19≤N) (by omega) save (by split <;> norm_num)
      (δ:=PrefixPrepare.adjust N L c (3/2+((L:ℝ)-c)/12)) (.inr ⟨lt,.inl le_rfl⟩)
      (p0:=0) (i:=0) (.inl rfl) (.inl rfl) smallR hex'
    dsimp only [Recovery208.WidthProfile,GeometryCost,Width,adj',PrefixPrepare.adjust] at raw ⊢
    norm_num [aim,hp,hu,FlankDivisor.gain,ChainHead.factor,ReachExterior.tax,Dual1310Window.loss] at raw bonus
    by_cases free : 257≤N-c <;> simp only [free,ite_true,ite_false] at raw ⊢ <;> linarith only [raw,lu,cu,nn,lc,rc,credit,bonus,refundHead,mul_nonneg cu lb,mul_nonneg cu lc,mul_nonneg lc lb,sq_nonneg ((L:ℝ)-c-29)]
  intro lt slim _
  have cm : c≤380 := by have := g.root_left;omega
  have room : PrefixPrepare.Savings (N-c+1) (54/100) :=
    .inr (.inl ⟨by have := g.root_left;omega,rfl⟩)
  have raw := PrefixPrepare.raw (by omega) g (by omega : 19≤N) (by omega) room (by norm_num)
    (δ:=PrefixPrepare.adjust N L c (3/2+((L:ℝ)-c)/12)) (.inr ⟨lt,.inl le_rfl⟩)
    (p0:=0) (i:=0) (.inl rfl) (.inl rfl) smallR hex'
  have rc : (c:ℝ)≤R := by exact_mod_cast g.root_left.le.trans g.left_right
  dsimp only [GradeSquare.Gate,GradeSquare.X,GradeSquare.Y,GapCoreSquare.V,PrefixPrepare.adjust,
    Recovery208.WidthProfile,GeometryCost,Width,adj',saving] at raw ⊢
  have credit := mul_le_mul_of_nonneg_right (CrowdedMoment.late cm) cu
  by_cases sc : m=11 ∧ R-c-1<86 <;> simp only [sc,and_self,ite_true,ite_false] at raw ⊢ <;>
    linarith only [raw,lu,cu,nn,rc,credit]

end
end JSP233.GradeProfile
