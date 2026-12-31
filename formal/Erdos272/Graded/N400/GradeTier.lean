module

public import Erdos272.Graded.N400.GradeOmitTest
public import Erdos272.Graded.N365.GradeBelowPairs
public import Erdos272.Graded.N400.GradeGain
import all Erdos272.Graded.N400.GradeRelay
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeTier
open StarCompletion GradeMass GradeWindow GradeBlock GradePivot
open FirstSparseCut20258 PrivatePairExistence Density41 SparseSmall39
open GradeOmit (Band)
open GradeRange (ceilingZ)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000

/-- Invert the improved class bound only in the smallest prefix. -/
def light (n m : ℕ) :=
  (2*((m-1)*(m-1)+2)*(n+41)+636*m+2*(277-n)-loss (m-3)-
    (m-4)*(2*(n+41)-(3*(m-3)+4)))/2

def front (m n : ℕ) : List Caps :=
  [⟨light (GradeOmit.adjusted n m) m,m,0⟩,⟨ceilingZ (GradeOmit.adjusted n m) m (m-1),n,0⟩,
   ⟨GradeLow.ceiling (GradeOmit.adjusted n m) m (m-1),GradePacking.threshold n m (m-1) 4,0⟩,
   ⟨min (GradeLow.ceiling (GradeOmit.adjusted n m) m (m-1)) (GradeCrowd.limit (GradeOmit.adjusted n m) m (m-1)),DegreeBudget n m,0⟩]

def short (m n : ℕ) : List Caps :=
  [⟨PrefixCost.ordinary (GradeOmit.adjusted n m) m (m-1),m+smallLayer m n,m⟩]

def full (m n : ℕ) : List Caps :=
  [⟨ceilingZ (GradeOmit.adjusted n m) m m,smallLayer m n,0⟩,⟨PrefixCost.ordinary (GradeOmit.adjusted n m) m m,m*m,0⟩]

/-- Price both terminal lengths at the next level, using the actual cut
for single-mark avoidance and the class bound for the population at m. -/
structure Later (a b m : ℕ) : Prop where
  penult : Band a b m (m-1) (m+1) (short m) m
  last : Band a b m m (m+1) (full m) m

/-- Start at a prefix for which the mass bound alone controls the
first dense case. At length 21 and above only two positions remain. -/
def origin (m : ℕ) :=
  if m≤8 then m-1 else if m≤10 then 7 else if m≤16 then 8 else if m≤19 then min 10 (m-8)
  else if m=20 then 13 else m-1

theorem origin_bound {m : ℕ} (lo : 7≤m) : 6≤origin m ∧ origin m<m := by
  unfold origin
  split_ifs <;> omega

def frontCap (m : ℕ) := if 9≤m ∧ m≤20 then m-2 else m

abbrev Early (a b m j u : ℕ) :=
  GradeOmit.Front true a b m (origin m) (max (origin m) j) u (frontCap m)
abbrev Middle (a b m : ℕ) := Band a b (m-1) (m-1) m (front m)

open PrefixCharge (safe)
open RowWindow (Row)

/-- Reuse every local inequality for both the short and the
penultimate population. -/
def both (s m j u k h ρ : ℕ) (rs ts : List Row) (ys bs : List ℕ) (n : ℕ) :=
  GradeOmit.probe true s m (origin m) (max (origin m) j) u k h ρ (frontCap m) rs ts ys bs n &&
  GradeOmit.test s m (m-1) (m-1) m k h ρ (front m) rs ts ys n

theorem step {s a b m j k h ρ : ℕ} (rs ts : List Row) (ys bs ns : List ℕ)
    (bounds : 290≤a ∧ b≤698 ∧ 4≤j ∧ 7≤m ∧ 9≤k ∧ k≤m ∧ (b+1)/2≤h ∧ s+2≤a)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (locals : GradeCell.short rs ts k m h 2 ys=true)
    (cells : GradeCell.cells (rs++ts) m h ρ 2 ns=true)
    (tab : (List.range' a (b+1-a)).all (both s m j m k h ρ rs ts ys bs)=true) :
    Early a b m j m ∧ Middle a b m := by
  simp only [List.all_eq_true,both,Bool.and_eq_true] at tab
  have := origin_bound (show 7≤m by omega)
  refine ⟨GradeOmit.stop true (s:=s) (k:=k) rs ts ys bs ns (by omega) tall ok locals cells
    (List.all_eq_true.mpr fun n hn => (tab n hn).1),?_⟩
  refine GradeOmit.certify (s:=s) (t:=m-1) (high:=b) rs ts ns k ys (by omega) tall ok cells ?_
    (List.all_eq_true.mpr fun n hn => (tab n hn).2)
  exact List.all_eq_true.mpr fun i hi => List.all_eq_true.mp locals i
    (List.mem_range.mpr (by have := List.mem_range.mp hi; omega))

def next (s m k h ρ : ℕ) (rs ts : List Row) (ys : List ℕ) (n : ℕ) :=
  GradeOmit.test s m m (m-1) (m+1) k h ρ (short m) rs ts ys n &&
  GradeOmit.test s m m m (m+1) k h ρ (full m) rs ts ys n

theorem lift {s a b m k h ρ : ℕ} (rs ts : List Row) (ys ns : List ℕ)
    (bounds : 290≤a ∧ b≤698 ∧ 7≤m ∧ 9≤k ∧ k≤m+1 ∧ (b+1)/2≤h ∧ s+2≤a)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (locals : GradeCell.short rs ts k (m+1) h (m-1-1) ys=true)
    (cells : GradeCell.cells (rs++ts) (m+1) h ρ 2 ns=true)
    (tab : (List.range' a (b+1-a)).all (next s m k h ρ rs ts ys)=true) :
    Later a b m := by
  simp only [List.all_eq_true,next,Bool.and_eq_true] at tab
  refine ⟨GradeOmit.certify (s:=s) (t:=m-1) (high:=b) rs ts ns k ys (by omega) tall ok cells locals
    (List.all_eq_true.mpr fun n hn => (tab n hn).1),?_⟩
  refine GradeOmit.certify (s:=s) (t:=m) (high:=b) rs ts ns k ys (by omega) tall ok cells ?_
    (List.all_eq_true.mpr fun n hn => (tab n hn).2)
  exact List.all_eq_true.mpr fun i hi => List.all_eq_true.mp locals i
    (List.mem_range.mpr (by have := List.mem_range.mp hi; omega))

variable {a b N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem split (left : Early a b m 6 (m-2)) (right : Early a b m (m-1) m) :
    Early a b m 6 m := by
  intro n F c T P v lo hi law bad cut hp len top least start last vm frame
  by_cases small : v≤m-2
  · exact left lo hi law bad cut hp len top least start small vm frame
  exact right lo hi law bad cut hp len top least (by omega) last vm frame

private theorem excludeAt (bounds : 290≤a ∧ b≤698 ∧ 7≤m ∧ m≤23)
    (early : Early a b m 6 m) (tail : 9≤m ∧ m≤20 → Middle a b m ∧ Later a b m)
    (lo : a≤N) (hi : N≤b) (law : Legal (Ground N) F) (bad : GradeOmit.Eligible true N m F)
    (cut : Cut N F m c T) {P : Finset ℤ} (hp : P∈F) (len : 3≤P.card)
    (least : ∀ S∈F,P.card≤S.card) : False := by
  have h := origin_bound (show 7≤m by omega)
  obtain ⟨v,lv,vm,frame⟩ := GradeRelay.first (r:=origin m) (by omega) law cut (by omega) (by omega)
  by_cases small : P.card≤frontCap m
  · exact early lo hi law bad cut hp len small least (by omega) vm vm frame
  have top := (least T (actual_sparse_membership.mp cut.omitter).1).trans cut.size.le
  unfold frontCap at small
  have short : 9≤m ∧ m≤20 := by split at small <;> omega
  rw [ite_eq_left short] at small
  obtain ⟨middle,later⟩ := tail short
  have zero {k} (h : k≤P.card) : (before F k).card≤0 := by
    rw [show before F k=∅ from Finset.eq_empty_of_forall_notMem fun S hs =>
      (Finset.mem_filter.mp hs).2.not_ge (h.trans (least S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1))]
    exact le_rfl
  have start (S) (hs : S∈F) := (show m-1≤P.card by omega).trans (least S hs)
  have prices := middle lo hi law bad cut start
  let tar := GradeOmit.tariff (m:=m) (show N≤720 by omega)
  have width := tar.width
  have flat : 2*m≤GradeOmit.adjusted N m := by omega
  have limit := restriction_at tar flat law cut (by omega)
  have few : (before F m).card≤m := by
    by_contra! many
    by_cases below : (before F m).card≤N
    · exact prices _ (List.mem_cons_of_mem _ List.mem_cons_self)
        ⟨GradeRange.ceilingZ_le limit (by omega) le_rfl many,below,zero (by omega)⟩
    have cost := dense_prefix_at tar flat law cut (m-1) (by omega) (by omega)
      (by rw [Nat.sub_add_cancel (by omega : 1≤m)];omega)
    have base : mass F≤GradeLow.ceiling (GradeOmit.adjusted N m) m (m-1) := by unfold GradeLow.ceiling; omega
    by_cases light : (before F m).card≤GradePacking.threshold N m (m-1) 4
    · exact prices _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        ⟨base,light,zero (by omega)⟩
    have extra := GradeCrowd.dense_at (v:=m-1) tar law cut (by omega)
      (by omega) (by omega) start (by rw [Nat.sub_add_cancel (by omega : 1≤m)];omega)
    exact prices _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      ⟨le_min base extra,GradeWeight.rooted law cut (Finset.Subset.refl _),zero (by omega)⟩
  let H := (CrookedMembers F).filter fun S => S.card=m
  rcases quota_or_cheap_at tar flat (by omega) law cut
    (A:=H) (Finset.filter_subset _ _) (fun _ h => (Finset.mem_filter.mp h).2) with cheap|quota
  · exact prices _ List.mem_cons_self
      ⟨by change mass F≤light (GradeOmit.adjusted N m) m; unfold light; unfold Cheap at cheap; omega,few,zero (by omega)⟩
  have num : (before F (m+1)).card≤(before F m).card+smallLayer m N := by
    refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le (before F m) H).trans
      (Nat.add_le_add_left quota _))
    intro S hs
    obtain ⟨i,j⟩ := Finset.mem_filter.mp hs
    simp only [before,H,Finset.mem_union,Finset.mem_filter,i,true_and]
    omega
  have basic : mass F≤PrefixCost.ordinary (GradeOmit.adjusted N m) m P.card :=
    tar.simple law cut hp (by omega) le_rfl top
  by_cases eq : P.card=m
  · rw [eq] at basic
    have bill := later.last lo hi law bad cut (fun S hs => eq.ge.trans (least S hs))
    have none := zero eq.ge
    by_cases low : (before F (m+1)).card≤m*m
    · exact bill _ (List.mem_cons_of_mem _ List.mem_cons_self) ⟨basic,low,none⟩
    have bound := limit m le_rfl (by simpa using Nat.lt_of_not_ge low)
    exact bill _ List.mem_cons_self
      ⟨by change mass F≤ceilingZ (GradeOmit.adjusted N m) m m; unfold ceilingZ; omega,by change _≤smallLayer m N; omega,none⟩
  rw [show P.card=m-1 by omega] at basic
  exact later.penult lo hi law bad cut start _ List.mem_cons_self
    ⟨basic,num.trans (Nat.add_le_add_right few _),few⟩

theorem window (bounds : 290≤a ∧ b≤698 ∧ 7≤m ∧ m≤23 ∧
      (b=499 ∨ b=607 ∨ b=646 ∨ b=661 ∨ b=677 ∨ b=698))
    (early : Early a b m 6 m) (tail : 9≤m ∧ m≤20 → Middle a b m ∧ Later a b m)
    (lo : a≤N) (hi : N≤b) (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : Cut N F m c T) : False := by
  by_cases high : 400≤N
  · obtain ⟨P,hp,len,least⟩ := GradeRelay.shortest high (by omega) law bad cut (by omega)
    obtain ⟨up,bound,fixed,start,le⟩ := GradePad.cover m high hi bounds.2.2.2.2
    obtain ⟨larger,still⟩ := GradePad.extend up law cut
    exact excludeAt (by omega) early tail (lo.trans up) bound larger
      ⟨fixed,N,(show 2≤GradePad.left (GradePad.right N m) m by omega),le,up,law,bad⟩ still hp len least
  obtain ⟨P,hp,len,least⟩ := GradeBelow.shortest (by omega) (by omega) law bad cut (by omega)
  have same : GradePad.endpoints (GradePad.group m) N=(N,N) := by
    have table : [0,1,2,3,4].all (fun g => (List.range' 290 110).all fun n =>
        decide (GradePad.endpoints g n=(n,n)))=true := by decide +kernel
    have key : GradePad.group m ∈ [0,1,2,3,4] := by unfold GradePad.group; split_ifs <;> simp
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table _ key) N
      (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  have start : GradeOmit.baseline true N m=N := by simp [GradeOmit.baseline,GradePad.left,same]
  have fixed : GradeOmit.endpoint true N m=N := by simp [GradeOmit.endpoint,GradePad.right,same]
  exact excludeAt (by omega) early tail lo hi law
    ⟨fixed,N,by omega,start.le,le_rfl,law,bad⟩ cut hp len least

theorem exclude (bounds : 290≤a ∧ b≤698 ∧ 9≤m ∧ m≤20 ∧
      (b=499 ∨ b=607 ∨ b=646 ∨ b=661 ∨ b=677 ∨ b=698))
    (early : Early a b m 6 m) (middle : Middle a b m) (later : Later a b m)
    (lo : a≤N) (hi : N≤b) (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : Cut N F m c T) : False :=
  window (by omega) early (fun _ => ⟨middle,later⟩) lo hi law bad cut

end JSP233.GradeTier
