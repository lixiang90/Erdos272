module

public import Erdos272.Graded.N400.GradeProfile
import all Erdos272.Arithmetic.N724.FlankDivisor

@[expose] public section
namespace JSP233.GradeStrip
open StarCompletion APGeometry APCount41 APPrepare49 PreparedClasses50 LocalRecovery208 HarmonicAbel29
open CovarianceFamily214 RootModel291012 GapCoreMoment
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 12000

def Row (m : ℕ) (z f y : ℝ) : Prop :=
  (m=1 ∧ z=0 ∧ f=0 ∧ y=776/100) ∨
  (m=2 ∧ z=1/4 ∧ f=1/2 ∧ y=826/100) ∨
  (m=3 ∧ z=13/36 ∧ f=84/100 ∧ y=859/100) ∨
  (m=4 ∧ z=61/144 ∧ f=13/12 ∧ y=879/100)

variable {N c L R m : ℕ} {z f y : ℝ} {P T : Finset ℤ} {F : Finset (Finset ℤ)}

theorem spec (row : Row m z f y) : FocalExterior.Spec m z := by
  rcases row with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> simp [FocalExterior.Spec]

open FlankDivisor in
private theorem short {a b : ℕ} (row : Row m z f y)
    (ab : a<b) (lo : 26≤b) (hi : b<699) :
    Dual1310Divisor.total m b-Dual1310Divisor.total m a ≤
      (6438/10000-z)*((b:ℝ)-a-1)+1065/100-y := by
  have test {d l h z0 : ℕ} (m1 : 1≤m ∧ m≤11) (floor : checkAt a m d l h=true)
      (ceil : tail b m+z0≤d*b)
      (norm : (d:ℝ)≤100000000*(6438/10000-z) ∧
        d+100000*(l:ℝ)+2560000≤z0+100000000*(1065/100-y)) :
      Dual1310Divisor.total m b-Dual1310Divisor.total m a ≤
        (6438/10000-z)*((b:ℝ)-a-1)+1065/100-y := by
    have lft : (d:ℝ)*a≤tail a m+100000*l := by exact_mod_cast (of_decide_eq_true floor).1
    have rgt : (tail b m:ℝ)+z0≤d*b := by exact_mod_cast ceil
    have diff : (a:ℝ)+1≤b := by exact_mod_cast ab
    have slope := mul_le_mul_of_nonneg_right norm.1 (show 0≤(b:ℝ)-a-1 by linarith only [diff])
    linarith only [norm.2,slope,lft,rgt,(rounded a (exact_tail m a m1.1 m1.2 (by omega)) (by omega)).1,
      (rounded b (exact_tail m b m1.1 m1.2 (by omega)) (by omega)).2]
  by_cases near : b<31
  · have lk : (List.range 30).all (fun n => checkAt n 1 64380000 2500 0 &&
        checkAt n 2 39380000 2500 0 && checkAt n 3 28268888 2500 0 &&
        checkAt n 4 22018888 2500 0)=true := by decide +kernel
    have uk : (List.range' 26 5).all (fun n => decide
        (tail n 1+150000000≤64380000*n ∧ tail n 2+150000000≤39380000*n ∧
         tail n 3+150000000≤28268888*n ∧ tail n 4+150000000≤22018888*n))=true := by decide +kernel
    have x := List.all_eq_true.mp lk a (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true] at x
    obtain ⟨p,q,r,s⟩ := of_decide_eq_true (List.all_eq_true.mp uk b
      (List.mem_range'_1.mpr ⟨lo,near⟩))
    rcases row with ⟨rfl,rfl,_,rfl⟩|⟨rfl,rfl,_,rfl⟩|⟨rfl,rfl,_,rfl⟩|⟨rfl,rfl,_,rfl⟩
    · exact test (by decide) x.1.1.1 p (by norm_num)
    · exact test (by decide) x.1.1.2 q (by norm_num)
    · exact test (by decide) x.1.2 r (by norm_num)
    · exact test (by decide) x.2 s (by norm_num)
  have x := valid a (by omega)
  let check := fun n => decide (tail n 1+158000000≤64380000*n ∧ tail n 2+158000000≤39380000*n ∧
    tail n 3+158000000≤28268888*n ∧ tail n 4+158000000≤22018888*n)
  have up : check b=true := by
    by_cases low : b<211
    · have table : (List.range' 31 180).all check=true := by decide +kernel
      exact List.all_eq_true.mp table _ (List.mem_range'_1.mpr ⟨by omega,low⟩)
    obtain ⟨i,j,k,l,_⟩ := valid b (by omega)
    have hi := (of_decide_eq_true i).2 (by omega)
    have hj := (of_decide_eq_true j).2 (by omega)
    have hk := (of_decide_eq_true k).2 (by omega)
    have hl := (of_decide_eq_true l).2 (by omega)
    dsimp only [check]
    exact decide_eq_true (by omega)
  obtain ⟨p,q,r,s⟩ := of_decide_eq_true up
  rcases row with ⟨rfl,rfl,_,rfl⟩|⟨rfl,rfl,_,rfl⟩|⟨rfl,rfl,_,rfl⟩|⟨rfl,rfl,_,rfl⟩
  · exact test (by decide) x.1 p (by norm_num)
  · exact test (by decide) x.2.1 q (by norm_num)
  · exact test (by decide) x.2.2.1 r (by norm_num)
  · exact test (by decide) x.2.2.2.1 s (by norm_num)

/-- Retain the mixed left term even when L=R. -/
def Gate (n l b c z f y E α : ℝ) : Prop :=
  23359/80000*l^2+(164/1000*l+c/12)*(l-c)-z*l*b-(6438/10000-z)*c*b+b^2/2 ≤
    7.5*n+(6.73+α+f)*l-y*c+(f-1/2)*b+95+E

theorem gate {α : ℝ} (hl : Harmonic L≤α) (lo : 290≤N) (hi : N<699) (g : Start N c L R F P T)
    (big : ∀ S∈F,(c:ℤ)∉S → 26≤S.card) (row : Row m z f y) :
    Gate N L ((N:ℝ)-R) c z f y ((Omitted N c F).card+(HighSteps F c m).card) α := by
  have spec := spec row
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
  have rootV (S) (hs : S∈V) : (c:ℤ)∈S := (Finset.mem_filter.mp hs).2.2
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
  have uh := ChainHead.head m z spec (Nat.zero_le L) (.inl rfl)
    (fun S hs _ => le_trans (by norm_num : ((0:ℕ):ℤ)≤1)
      ((mem_ground N _).mp (legal.1 S (su hs) (low_spec (isAP_nonempty (hm S (su hs)).2.1)).1)).1) (Nat.zero_le L) (.inl rfl)
    (fun S hs _ => le_trans (by norm_num : ((0:ℕ):ℤ)≤1)
      ((mem_ground N _).mp (legal.1 S (su hs) (low_spec (isAP_nonempty (hm S (su hs)).2.1)).1)).1)
    g.right_ground (loc su)
    (fun S hs => (hm S (su hs)).2.1)
    (fun S hs => Finset.mem_Icc.mpr ⟨(hm S (su hs)).2.2.2.1,(Finset.mem_filter.mp hs).2⟩)
    (fun S hs => (hm S (su hs)).2.2.2.2)
  have head : (U.card:ℝ) ≤ z*L*((N:ℝ)-R)+f*Width N L R+3 := by
    rcases row with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩ <;>
      norm_num [ChainHead.factor,Width,FocalExterior.extra] at uh ⊢ <;> linarith only [uh]
  have tail : (V.card:ℝ) ≤ c*(Dual1310Divisor.total m (N-c)-
      Dual1310Divisor.total m (R-c-1)) := by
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
    exact capV.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) nonneg)
  have lr := g.left_right
  have dim : R-c-1<N-c := by have := g.root_left; have := g.right_ground; omega
  have ground : P⊆Finset.Icc (L:ℤ) (N:ℤ) := fun a ha => Finset.mem_Icc.mpr
    ⟨g.right_lower _ ha,
     ((mem_ground _ _).mp (g.legal.1 _ (Finset.mem_sdiff.mp g.right_member).1 ha)).2⟩
  have le := (big _ (Finset.mem_sdiff.mp g.right_member).1 g.right_avoids).trans (Finset.card_le_card ground)
  rw [Int.card_Icc] at le
  have span := short row dim (by have := g.root_left;omega) (by omega)
  rw [Nat.cast_sub (by omega : c≤N),Nat.cast_sub (by have := g.root_left; have := g.left_right; omega : 1≤R-c),
    Nat.cast_sub (g.root_left.trans_le g.left_right).le,Nat.cast_one] at span
  let adj := (129/200-z)*(-(L:ℝ))*((N:ℝ)-R)+(6438/10000-z)*c*((N:ℝ)-R)+
    (c:ℝ)*(1065/100-y)+f*Width N L R+3+(HighSteps F c m).card
  have hex : (A.card:ℝ) ≤
      (129/200:ℝ)*L*((N:ℝ)-R)+Width N L R*Harmonic N+N-
      (1:ℝ)*N-Harmonic N*Width N L R+adj := by
    dsimp only [Width,adj]
    dsimp only [Width] at head
    linarith only [head,tail,part,mul_le_mul_of_nonneg_left span (Nat.cast_nonneg (α:=ℝ) c)]
  have cl := g.root_left
  have h := g.left_right.trans g.right_ground
  have raw := PrefixPrepare.raw (by omega) g (by omega : 19≤N) (by omega) (u:=0)
    (.inl rfl) (by norm_num) (δ:=0) (.inl rfl)
    (p0:=0) (i:=0) (.inl rfl) (.inl rfl) smallR hex
  have hl := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) L)
  have credit := mul_le_mul_of_nonneg_right (CrowdedMoment.all c)
    (Nat.cast_nonneg (α:=ℝ) c)
  dsimp only [Gate,Recovery208.WidthProfile,GeometryCost,Width,adj] at raw ⊢
  linarith only [raw,hl,credit]

end
end JSP233.GradeStrip
