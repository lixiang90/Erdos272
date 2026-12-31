module

public import Erdos272.Graded.N400.GradeShort
public import Erdos272.Graded.N400.GradeStart
import all Erdos272.Graded.N400.GradeStart
import all Erdos272.Counting.N699.CenterWitness

@[expose] public section
namespace JSP233.GradeDirection
open StarCompletion APGeometry PrivatePairExistence ReachWitness WitnessInterval43
open RestrictedWitness44 RootedIntervals46 ResiduePool46 ResidueSpacing46 MeetingPool46
open APClasses88404 ProgressionPartition20258 StrideQuotients20258 NonIntervalAP47
open OneSided47 Straddling47 ResidueRoot47 CrossGap20258
open CenterWitness EndpointEval131 SimplexMoment57 PrefixSuper127 LongTerminal35
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-- Increase the outside count h at fixed total h+j first. Only then
use the total bound on the progression. The quadratic loss in l absorbs
the rounding error from its two outer pieces. -/
private theorem area {n l w h j : ℝ} (hn : 290≤n) (hl : 0≤l) (hw : 0≤w)
    (eq : l+w=n-1) (hh : h≤w) (hj : j≤l) (sparse : 3*h≤w+6)
    (size : 3*(h+j)≤n+2) :
    l^2/4+h*(n-1)-h^2/2+j*(w-h)≤5*n^2/18+n/9+4 := by
  have we : w=n-1-l := by linarith
  by_cases small : w<3
  · linarith only [mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hh),
      mul_nonneg hw (sub_nonneg.mpr hh),sq_nonneg h,
      mul_le_mul_of_nonneg_right hl hw, mul_le_mul_of_nonneg_right small.le (show 0≤n-1 by linarith),
      mul_le_mul_of_nonneg_right (show l≤n-1 by linarith) hl,
      mul_le_mul_of_nonneg_right (show l≤n-1 by linarith) (show 0≤n-1 by linarith),
      mul_le_mul_of_nonneg_left hn (show 0≤n by linarith),hn,congrArg (· * h) eq,congrArg (· * w) eq]
  let H := (n-1-l)/3+2
  have dh : 0≤H-h := by unfold H; linarith
  have grow := mul_nonneg dh (show 0≤l-j+(H-h)/2 by linarith)
  have fill := mul_nonneg (show 0≤(n+2)/3-(h+j) by linarith)
    (show 0≤n-1-l-H by unfold H; linarith)
  rw [we]
  unfold H at grow fill
  linarith only [grow,fill,sq_nonneg (l-12)]

private theorem pool {N : ℕ} {P : Finset ℤ} {c a k u v : ℤ}
    (lo : 290≤N) (hc : c∈Ground N) (mem : P⊆Ground N) (out : c∉P)
    (hu : 1≤u) (uc : u≤c) (cv : c≤v) (hv : v≤N)
    (hk : 3≤k) (ap : APAt k a P) :
    ((IntervalPool (Ground N) c u v P).card:ℝ)≤5*(N:ℝ)^2/18+N/9+4 := by
  let U := (Ground N).erase c
  let D := (Finset.Icc u v).erase c
  have sub : D⊆U := by
    intro z hz
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hz
    have := Finset.mem_Icc.mp h
    exact Finset.mem_erase.mpr ⟨ne,(mem_ground N z).mpr (by omega)⟩
  have inc : P⊆U := fun z hz => Finset.mem_erase.mpr ⟨fun e => out (e ▸ hz),mem hz⟩
  have un : U.card+1=N := (Finset.card_erase_add_one hc).trans (ground_card N)
  have num : (U.card:ℝ)=(N:ℝ)-1 := by
    linarith only [show (U.card:ℝ)+1=N by exact_mod_cast un]
  have both : (Finset.Ico u c).card+(Finset.Ioc c v).card=D.card := by
    have v1 : D.card+1=(Finset.Icc u v).card :=
      Finset.card_erase_add_one (Finset.mem_Icc.mpr ⟨uc,cv⟩)
    rw [Int.card_Icc] at v1
    rw [Int.card_Ico,Int.card_Ioc]
    omega
  have ground := mem
  rw [StarBoundConcrete30.ground_eq_Icc] at ground
  have size : 3*((P\D).card+(P∩D).card)≤N+2 := by
    rw [Finset.card_sdiff_add_card_inter]
    by_cases p : P.card=0
    · omega
    have span := apAt_card_span ap (Finset.card_pos.mp (by omega)) ground
    have := mul_le_mul_of_nonneg_right hk (by omega : 0≤(P.card:ℤ)-1)
    omega
  obtain ⟨_,_,_,hm⟩ := ap
  have outside := actual_ground_residue_parts hc mem out hu uc cv hv hk
    (fun z hz => ((hm z).mp hz).2.2)
  have right : (P\D).card≤(U\D).card := Finset.card_le_card (Finset.sdiff_subset_sdiff inc (Finset.Subset.refl _))
  have part : (D.card:ℝ)+(U\D).card=(N:ℝ)-1 := by
    rw [←num,add_comm]; exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have cost := area (h:=(P\D).card) (j:=(P∩D).card)
    (by exact_mod_cast lo) (by positivity) (by positivity) part
    (by exact_mod_cast right) (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
    (by exact_mod_cast outside.1) (by exact_mod_cast size)
  have meet := actual_meeting_outside_card_le sub inc
  rw [num] at meet
  rw [actual_interval_pool_card,Nat.cast_add,Nat.cast_mul]
  rw [←both,Nat.cast_add] at cost
  linarith only [cost,meet,sq_nonneg (((Finset.Ico u c).card:ℝ)-(Finset.Ioc c v).card)]

/-- The same hyperbola estimate as CenterWitness.window, with a variable
right endpoint and a single integer inequality including the first moment. -/
private theorem budget {N k e : ℕ} {c : ℤ} (hi : N-1≤k) (hc : c∈Ground N) (coeff : 27≤k)
    (test : d3Eval k+d3Eval (k/36)+5*d1Eval k≤2*e+1+d3Eval (k/4)+d3Eval (k/9)+2*arms k 27) :
    fee (Ground N) c≤e := by
  let a := c.toNat-1
  let b := N-c.toNat
  have le : a+b≤k := by have := (mem_ground N c).mp hc;unfold a b;omega
  have bounds (f : ℕ → ℕ) (z : f 0=0) (super :
      (∑ i∈Finset.Icc 1 a,f i)+(∑ i∈Finset.Icc 1 b,f i)≤∑ i∈Finset.Icc 1 (a+b),f i) :
      (∑ d∈Ground N,f (Distance c d)) ≤ ∑ i∈Finset.Icc 1 k,f i := by
    have split := TwoSidedMoment62.actual_distance_sum_split hc (fun d => (f d:ℝ)) (by simp [z])
    have eq : (∑ d∈Ground N,f (Distance c d))=(∑ i∈Finset.Icc 1 a,f i)+∑ i∈Finset.Icc 1 b,f i := by
      exact_mod_cast split
    exact eq.le.trans (super.trans (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl le)))
  have first := bounds (fun i => i.divisors.card) (by simp) (actual_first_moment_superadditive a b)
  have second := bounds (fun i => (unlinked i).card) (by simp [unlinked]) (combine a b)
  have pair := Finset.sum_congr (rfl : Finset.Icc 1 k=Finset.Icc 1 (k:ℕ)) (fun i _ => CenterWitness.identity i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at pair
  rw [d1Eval_sound,←first_moment_eq] at test
  rw [exactD,exactD,exactD,exactD] at test
  have := CompletePool126.actual_divisor_second_moment_full_two_three_nat k
  have three := CenterWitness.lower k 27 coeff
  unfold fee
  omega

def surplus (n : ℕ) := if 647≤n then n+n/2 else 0

private def fits (n e : ℕ) : Prop :=
  5*n^2+2*n+72+18*(10*n+e+1+compactTail (n-1) 1 40 {1}+surplus n)≤18*B n ∧
  7*n^2+16*(e+12*n+1)≤16*B n

private instance (n e : ℕ) : Decidable (fits n e) := by unfold fits; infer_instance

private theorem numeric {N : ℕ} {c : ℤ} (lo : 604≤N) (hi : N≤696) (hc : c∈Ground N) :
    ∃ e, fee (Ground N) c≤e ∧ fits N e := by
  have row {a k e : ℕ} (left : a≤N) (right : N≤k+1) (pos : 27≤k)
      (test : d3Eval k+d3Eval (k/36)+5*d1Eval k≤2*e+1+d3Eval (k/4)+d3Eval (k/9)+2*arms k 27)
      (tab : (List.range' a (k+2-a)).all (fun n => decide (fits n e))=true) :
      ∃ e, fee (Ground N) c≤e ∧ fits N e :=
    ⟨e,budget (by omega) hc pos test,of_decide_eq_true (List.all_eq_true.mp tab N
      (List.mem_range'_1.mpr ⟨left,by omega⟩))⟩
  by_cases h610 : N≤610
  · exact row (a:=604) (k:=609) (e:=13779) (by omega) (by omega) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h624 : N≤624
  · exact row (a:=611) (k:=623) (e:=14149) (by omega) (by omega) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h646 : N≤646
  · exact row (a:=625) (k:=645) (e:=14847) (by omega) (by omega) (by decide)
      (by decide +kernel) (by decide +kernel)
  by_cases h662 : N≤662
  · exact row (a:=647) (k:=661) (e:=15383) (by omega) (by omega) (by decide)
      (by decide +kernel) (by decide +kernel)
  exact row (a:=663) (k:=695) (e:=16345) (by omega) (by omega) (by decide)
      (by decide +kernel) (by decide +kernel)

open GradeEscape (escapes)

def Oriented (N : ℕ) (F : Finset (Finset ℤ)) (c : ℤ) : Prop :=
  (∃ P∈escapes F c, (∀ x∈P, x<c) ∨ ∀ x∈P, c<x) ∧
  (LargeStepAvoider (escapes F c) c → surplus N<(StepAP (escapes F c) 1).card)

/-- Keep all avoiding progressions, removing only crooked avoiders.
A step at least three forces many avoiding unit intervals. If there
is no such step, the parity estimate excludes a purely crossing family. -/
theorem orient {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (lo : 604≤N) (hi : N≤696) (hc : c∈Ground N) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : ∀ S∈F, S.card≤GradeWindow.cutoff N → c∈S)
    (few : ((CrookedMembers F).filter (fun S => c∉S)).card<GradeOmitted.factor N*N) :
    Oriented N F c := by
  let E := (CrookedMembers F).filter fun S => c∉S
  let G := F\E
  let J := escapes F c
  have inc : G⊆F := Finset.sdiff_subset
  have leg : Legal (Ground N) G := ⟨fun S hs => law.1 S (inc hs),
    fun S hs U hu => law.2 S (inc hs) U (inc hu)⟩
  have through (S) (hs : S∈G) (crook : ¬IsAP S) : c∈S := by
    by_contra no
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inc hs,crook⟩,no⟩)
  have eq (P) : P∈J ↔ P∈G ∧ c∉P := by
    constructor
    · intro h
      obtain ⟨m,a⟩ := Finset.mem_filter.mp h
      obtain ⟨p,q⟩ := Finset.mem_filter.mp m
      exact ⟨Finset.mem_sdiff.mpr ⟨p,fun e =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp e).1).2 a⟩,q⟩
    rintro ⟨h,out⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inc h,out⟩,
      Classical.byContradiction (fun no => out (through P h no))⟩
  have part : G.card+E.card=F.card := Finset.card_sdiff_add_card_eq_card
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have small : E.card<9*N := by
    unfold GradeOmitted.factor at few; split_ifs at few <;> first | exact few | omega
  obtain ⟨e,cap,ok1,ok2⟩ := numeric lo hi hc
  have forced (large : LargeStepAvoider J c) : surplus N<(StepAP J 1).card := by
    obtain ⟨P,hP,out,d,hd,a,ap⟩ := large
    have p := ((eq P).mp hP).1
    obtain ⟨u,v,env,cost⟩ := avoider_budget c P leg p out through
    obtain ⟨l,uc,cv,r⟩ := actual_supported_envelope_ground hc leg env
    have area := pool (by omega : 290≤N) hc (leg.1 P p) out l uc cv r
      (by exact_mod_cast hd : (3:ℤ)≤d) ap
    have q : 18*(IntervalPool (Ground N) c u v P).card≤5*N^2+2*N+72 := by
      exact_mod_cast (show (18:ℝ)*(IntervalPool (Ground N) c u v P).card≤
        5*(N:ℝ)^2+2*N+72 by linarith only [area])
    have ends := GradeStart.at_end leg c
    have kept : ({1} : Finset ℕ)⊆Finset.Icc 1 (N-1) := Finset.singleton_subset_iff.mpr
      (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
    have aps := actual_AP_partition (k:=1) (by omega) leg _ kept (fun _ _ _ hs => card_two hs)
    rw [←compact_tail_eq (a:=40) (by omega) kept,Finset.sum_singleton] at aps
    have cover : StepAP G 1⊆RootedIntervals G c ∪ StepAP J 1 := by
      intro S hs
      obtain ⟨m,u⟩ := Finset.mem_filter.mp hs
      by_cases h : c∈S
      · obtain ⟨p,ap1⟩ := ap_at hs
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,h,actual_step_one_interval ap1⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(eq S).mpr ⟨m,h⟩,u⟩)
    have cards := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
    have all : (G.filter IsAP).card+(CrookedMembers G).card=G.card :=
      Finset.card_filter_add_card_filter_not _
    omega
  refine ⟨?_,forced⟩
  by_contra none
  have cross := actual_no_one_sided_cross (F:=G) (c:=c) (by
    rintro ⟨P,hp,out,side⟩
    exact none ⟨P,(eq P).mpr ⟨hp,out⟩,side⟩)
  have no : ¬LargeStepAvoider G c := by
    rintro ⟨P,hp,out,step⟩
    have pos := forced ⟨P,(eq P).mpr ⟨hp,out⟩,out,step⟩
    obtain ⟨S,hs⟩ := Finset.card_pos.mp (show 0<(StepAP J 1).card by omega)
    obtain ⟨mem,miss⟩ := (eq S).mp (APClasses88404.subset _ _ hs)
    obtain ⟨a,ap⟩ := ap_at hs
    exact miss (actual_interval_straddled_root (actual_step_one_interval ap) (cross S mem miss))
  obtain ⟨P,hp,out,ap⟩ := GradeEscape.progression (by omega) (by omega) hc law bad root few
  have hit : P∈J := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp,out⟩,ap⟩
  have ne : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have bound := ReachWitness.two_step (e:=(e:ℝ)/N) (by omega : 6≤N)
    (by rw [div_mul_cancel₀ _ ne]; exact_mod_cast cap) hc leg through cross no
    ⟨P,(eq P).mp hit⟩
  rw [add_mul,div_mul_cancel₀ _ ne] at bound
  have key : 16*G.card≤7*N^2+16*(e+3*N+1) := by
    exact_mod_cast (show (16:ℝ)*G.card≤7*(N:ℝ)^2+16*(e+3*(N:ℝ)+1) by linarith only [bound])
  omega

end JSP233.GradeDirection
