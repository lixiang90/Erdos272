module

public import Erdos272.Graded.N400.GradeTrace
public import Erdos272.Graded.N400.GradeDirection
import all Erdos272.Graded.N400.GradeDirection
public import Erdos272.Graded.N400.GradeTransversal
public import Erdos272.Geometry.ResidueInterval137
public import Erdos272.Graded.N400.GradeStart
import all Erdos272.Graded.N400.GradeStart

@[expose] public section
namespace JSP233.GradeCross
open StarCompletion APGeometry PrivatePairExistence WitnessInterval43 RestrictedWitness44
open RootedIntervals46 ResiduePool46 MeetingPool46 ResidueInterval137 GradeTrace
open APClasses88404 ProgressionPartition20258 StrideQuotients20258 NonIntervalAP47
open OneSided47 Straddling47 ResidueRoot47 DenseDeletion40 CrossGap20258
open GradeWindow GradeEscape
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

/-- A crossing escape of step at least three forces this many
additional avoiding intervals. -/
def reserve (n : ℕ) := if n<414 then 50 else 50*(n-400)

def budgetFits (n e z : ℕ) : Bool :=
  let rest := n+e+compactTail (n-1) 1 40 {1}+reserve n
  decide ((5*n^2+2*n+72)/18+toll n 3 ((n-1)/2)+rest≤B n ∧
    (n^2+4*n)/4+z+toll n 4 ((n-1)/2)+rest≤B n ∧
    7*n^2+16*(3*n+1+e)≤16*B n)

private def fits (n : ℕ) := budgetFits n (GradeOmitted.factor n*n) (36*(n+10)/11)

private theorem chunk {a b : ℕ}
    (head : (List.range' a 9).all fits=true)
    (tail : (List.range' (a+9) b).all fits=true) : (List.range' a (b+9)).all fits=true := by
  change ((List.range' a 9 ++ List.range' (a+9) b).all fits)=true
  rw [List.all_append,head,tail]; rfl

private theorem numeric : (List.range' 400 297).all fits=true := by
  iterate 33 (apply chunk; · as_aux_lemma => decide +kernel)
  decide +kernel

/-- Outside density one quarter. Keep the total size fixed while
increasing h, then fill the remaining inside capacity. -/
private theorem area {n l w h j : ℝ} (hn : 290≤n) (hl : 0≤l) (hw : 0≤w)
    (eq : l+w=n-1) (hh : h≤w) (hj : j≤l) (sparse : 4*h≤w+8)
    (size : 4*(h+j)≤n+3) :
    l^2/4+h*(n-1)-h^2/2+j*(w-h)≤n^2/4+n := by
  have we : w=n-1-l := by linarith
  by_cases small : w<8/3
  · have bound := mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hh)
    have diff := mul_nonneg hw (sub_nonneg.mpr hh)
    have up := mul_le_mul_of_nonneg_right small.le (show 0≤n-1 by linarith)
    have ww := mul_le_mul_of_nonneg_right small.le hw
    rw [show l=n-1-w by linarith] at bound ⊢
    linarith only [bound,diff,up,ww,sq_nonneg h,hn,small]
  let H := (n-1-l)/4+2
  have dh : 0≤H-h := by unfold H; linarith
  have grow := mul_nonneg dh (show 0≤l-j+(H-h)/2 by linarith)
  have fill := mul_nonneg (show 0≤(n+3)/4-(h+j) by linarith)
    (show 0≤n-1-l-H by unfold H; linarith)
  have loss := mul_nonneg hw (show 0≤2*n-w by linarith)
  rw [we] at loss hw ⊢
  unfold H at grow fill
  linarith only [grow,fill,loss,hw]

private theorem pool4 {N k : ℕ} {P : Finset ℤ} {c b u v : ℤ}
    (lo : 290≤N) (hc : c∈Ground N) (mem : P⊆Ground N) (out : c∉P)
    (hu : 1≤u) (uc : u≤c) (cv : c≤v) (hv : v≤N)
    (hk : 4≤k) (ap : APAt (k:ℤ) b P) (size : 4*P.card≤N+3) :
    (IntervalPool (Ground N) c u v P).card≤(N^2+4*N)/4 := by
  let U := (Ground N).erase c
  let D := (Finset.Icc u v).erase c
  have sub : D⊆U := by
    intro z hz
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hz
    have := Finset.mem_Icc.mp h
    exact Finset.mem_erase.mpr ⟨ne,(mem_ground N z).mpr (by omega)⟩
  have inc : P⊆U := fun z hz => Finset.mem_erase.mpr ⟨fun e => out (e ▸ hz),mem hz⟩
  have un : U.card+1=N := (Finset.card_erase_add_one hc).trans (ground_card N)
  have dn : D.card+1=(Finset.Icc u v).card :=
    Finset.card_erase_add_one (Finset.mem_Icc.mpr ⟨uc,cv⟩)
  rw [Int.card_Icc] at dn
  have both : (Finset.Ico u c).card+(Finset.Ioc c v).card=D.card := by
    rw [Int.card_Ico,Int.card_Ioc]; omega
  have num : (U.card:ℝ)=(N:ℝ)-1 := by
    linarith only [show (U.card:ℝ)+1=N by exact_mod_cast un]
  have part : (D.card:ℝ)+(U\D).card=(N:ℝ)-1 := by
    rw [←num,add_comm]; exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have outside : 4*(P\D).card≤(U\D).card+8 := by
    have r := residue_outside_mass (N:=N) (L:=u.toNat) (R:=v.toNat)
      (by omega) (by omega) (by omega) (by omega : 0<k) b
    rw [Int.toNat_of_nonneg (by omega : 0≤u),Int.toNat_of_nonneg (by omega : 0≤v)] at r
    have cut : P\D⊆ResidueOutside N u v k b := by
      intro x hx
      obtain ⟨h,no⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨_,_,_,step⟩ := ap
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem h,fun i =>
        no (Finset.mem_erase.mpr ⟨fun eq => out (eq ▸ h),i⟩)⟩,((step x).mp h).2.2⟩
    have cap := (Nat.mul_le_mul_left k (Finset.card_le_card cut)).trans r
    have left := Finset.card_sdiff_add_card_eq_card sub
    by_cases small : (P\D).card≤2
    · omega
    have := Nat.mul_le_mul_right ((P\D).card-2) hk
    rw [Nat.mul_sub k, Nat.mul_sub 4] at this
    omega
  have right := Finset.card_le_card (Finset.sdiff_subset_sdiff inc (Finset.Subset.refl D))
  have sz : 4*((P\D).card+(P∩D).card)≤N+3 := by rw [Finset.card_sdiff_add_card_inter]; exact size
  have cost := area (h:=(P\D).card) (j:=(P∩D).card)
    (by exact_mod_cast lo) (by positivity) (by positivity) part
    (by exact_mod_cast right) (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
    (by exact_mod_cast outside) (by exact_mod_cast sz)
  have meet := actual_meeting_outside_card_le sub inc
  rw [num] at meet
  apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
  rw [←both,Nat.cast_add] at cost
  exact_mod_cast (show ((IntervalPool (Ground N) c u v P).card:ℝ)*4≤(N:ℝ)^2+4*N by
    rw [actual_interval_pool_card,Nat.cast_add,Nat.cast_mul]
    linarith only [cost,meet,sq_nonneg (((Finset.Ico u c).card:ℝ)-(Finset.Ioc c v).card)])

variable {N k : ℕ} {c b : ℤ} {F G : Finset (Finset ℤ)} {P : Finset ℤ}

private theorem step_bound (hc : c∈Ground N) (mem : P⊆Ground N)
    (cross : StraddlesRoot c P) (ap : APAt (k:ℤ) b P) : k*(P.card-1)≤N-1 := by
  have ne : P.Nonempty := ⟨_,cross.1.choose_spec.1⟩
  have span := apAt_card_span ap ne (by rw [←StarBoundConcrete30.ground_eq_Icc]; exact mem)
  have z := (mem_ground N c).mp hc
  have aux : (k:ℤ)*((P.card-1:ℕ):ℤ)≤((N-1:ℕ):ℤ) := by
    rw [Nat.cast_sub (show 1≤P.card from Finset.card_pos.mpr ne),Nat.cast_sub (by omega : 1≤N)]
    simpa only [Nat.cast_one] using span
  exact_mod_cast aux

/-- Bound the loss from the gaps in an AP by its span and a bound on its step. -/
theorem penalty {s d f : ℕ} (lo : 1≤N) (hk : 3≤k) (up : k≤d)
    (sk : k*(s-1)≤N-1) (key : d*(k-2).choose 2≤f*k) :
    s*(k-2).choose 2≤f*(N+(d-1))/d := by
  rw [Nat.mul_sub,Nat.mul_one] at sk
  apply (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr
  calc
    _ = s*(d*(k-2).choose 2) := by ring
    _ ≤ s*(f*k) := Nat.mul_le_mul_left _ key
    _ = f*(k*s) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem total {e z : ℕ} (lo : 290≤N) (row : budgetFits N e z=true)
    (hc : c∈Ground N) (law : Legal (Ground N) G)
    (through : ∀ S∈G,¬IsAP S → c∈S) (hp : P∈G) (out : c∉P) (cross : StraddlesRoot c P)
    (hk : 3≤k) (ap : APAt (k:ℤ) b P) (loss : P.card*(k-2).choose 2≤z) :
    (CrookedMembers G).card+(RootedIntervals G c).card+e+
      compactTail (N-1) 1 40 {1}+reserve N≤B N := by
  obtain ⟨u,v,env,cost⟩ := actual_meeting_crooked_interval_budget c P law
  obtain ⟨l,uc,cv,r⟩ := actual_supported_envelope_ground hc law env
  have part := actual_crooked_good_bad_partition G c P through
    (fun S hs bad => actual_avoider_meets_erase law hs hp (through S hs bad) out)
  have fee := exceptions hc law ap cross out
  have ends := GradeStart.at_end law c
  unfold budgetFits at row
  obtain ⟨small,big,_⟩ := of_decide_eq_true row
  rcases hk.eq_or_lt with e|gt
  · subst k
    have area := GradeDirection.pool lo hc (law.1 P hp) out l uc cv r (by norm_num : (3:ℤ)≤↑(3:ℕ)) ap
    have lim : (IntervalPool (Ground N) c u v P).card≤(5*N^2+2*N+72)/18 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<18)).mpr
      exact_mod_cast (show ((IntervalPool (Ground N) c u v P).card:ℝ)*18≤5*(N:ℝ)^2+2*N+72 by
        linarith only [area])
    rw [show (3-2:ℕ).choose 2=0 by decide,Nat.mul_zero] at fee
    omega
  have sk := step_bound hc (law.1 P hp) cross ap
  have bound := pool4 lo hc (law.1 P hp) out l uc cv r gt ap
    (by have := (Nat.mul_le_mul_right (P.card-1) gt).trans sk; omega)
  have same (j) : toll N k j=toll N 4 j := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [toll,ih,ite_eq_right (by omega : k≠3),ite_eq_right (by decide : 4≠3)]
  rw [same] at fee
  omega

def Facing (N : ℕ) (F : Finset (Finset ℤ)) (c : ℤ) : Prop :=
  (∃ P∈escapes F c, (∀ x∈P,x<c) ∨ ∀ x∈P,c<x) ∧
  (∀ P∈escapes F c, StraddlesRoot c P → ∀ k : ℕ,3≤k → ∀ b,APAt (k:ℤ) b P →
    reserve N<(StepAP (escapes F c) 1).card)

/-- Reuse the crossing and parity arguments for any certified omitter and gap budgets. -/
theorem orient_with {e z : ℕ} (lo : 290≤N) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (bad : B N<F.card)
    (few : ((CrookedMembers F).filter (fun S => c∉S)).card<e)
    (existsAP : (escapes F c).Nonempty) (check : budgetFits N e z=true)
    (control : ∀ P∈escapes F c, ∀ k : ℕ, 3≤k → k*(P.card-1)≤N-1 →
      P.card*(k-2).choose 2≤z) : Facing N F c := by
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
  change E.card<_ at few
  have forced (P) (hp : P∈J) (cross : StraddlesRoot c P) (k : ℕ) (hk : 3≤k)
      (b) (ap : APAt (k:ℤ) b P) : reserve N<(StepAP J 1).card := by
    obtain ⟨p,out⟩ := (eq P).mp hp
    have damage := control P hp k hk (step_bound hc (leg.1 P p) cross ap)
    have budget := total lo check hc leg through p out cross hk ap damage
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
    rintro ⟨P,hp,out,k,hk,b,ap⟩
    have pos := forced P ((eq P).mpr ⟨hp,out⟩) (cross P hp out) k hk b ap
    obtain ⟨S,hs⟩ := Finset.card_pos.mp (show 0<(StepAP J 1).card by omega)
    obtain ⟨mem,miss⟩ := (eq S).mp (APClasses88404.subset _ _ hs)
    obtain ⟨a,h⟩ := ap_at hs
    exact miss (actual_interval_straddled_root (actual_step_one_interval h) (cross S mem miss))
  obtain ⟨P,hit⟩ := existsAP
  have cost := GradeResidue.parity leg through cross no ⟨P,(eq P).mp hit⟩
  unfold budgetFits at check
  have ceiling := (of_decide_eq_true check).2.2
  omega

/-- Orient the common-root branch on the entire finite window. -/
theorem orient (lo : 400≤N) (hi : N≤696) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (bad : B N<F.card)
    (root : ∀ S∈F,S.card≤cutoff N → c∈S)
    (few : ((CrookedMembers F).filter (fun S => c∉S)).card<GradeOmitted.factor N*N) :
    Facing N F c := by
  obtain ⟨P,hp,out,ap⟩ := GradeEscape.progression lo (by omega) hc law bad root few
  have hit : P∈escapes F c := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp,out⟩,ap⟩
  have row := List.all_eq_true.mp numeric N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  refine orient_with (by omega) hc law bad few ⟨P,hit⟩ row ?_
  intro Q hq k hk sk
  have len := transversal lo hi law bad root Q (Finset.mem_filter.mp hq).1
  unfold reach at len
  have up : k≤11 := by
    by_contra! no
    have := (Nat.mul_le_mul_right (Q.card-1) no).trans sk
    omega
  exact penalty (by omega) hk up sk (f:=36) (by interval_cases k <;> decide)

end JSP233.GradeCross
