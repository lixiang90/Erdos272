module

public import Erdos272.Graded.N400.GradeRate
public import Erdos272.Graded.N400.GradeSolo
public import Erdos272.Graded.N400.GradeStride
import all Erdos272.Counting.N750.SpanJoint
import all Erdos272.Counting.N750.SpanMarks

@[expose] public section
namespace JSP233.GradeOmit
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open FirstSparseCut20258 PrivatePairExistence SparseSmall39 Density41 AnchorCompletion38 APClasses88404
open SpanWindow StrideWindow ConcentratedPopulation20258
open DoubleWindow (Pivot single)
open CoverWindow (zone zone_segment zone_sub outside)
open SplitWindow (missed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {n a m d : ℕ} {F A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
  {c : ℤ} {T : Finset ℤ}

/-- At defect one, the member avoiding x forces a hit on the core itself.
The same bound works without any assumption on the length of the avoider
relative to the marked members. -/
theorem outer (law : Legal (Ground n) F) (cut : Cut n F m c T) (inc : A⊆F)
    (few : ∀ S∈A,(S\P S).card≤1) {o : ℕ}
    (pair : ∀ t x,((A.filter fun S => t∈P S).filter fun S => x∈S\P S).card≤o)
    (x : ℤ) : (A.filter fun S => x∈S\P S).card≤m*o := by
  let G := A.filter fun S => x∈S\P S
  rcases G.eq_empty_or_nonempty with e|⟨S,hs⟩
  · change G.card≤_
    simp [e]
  obtain ⟨i,hx⟩ := Finset.mem_filter.mp hs
  obtain ⟨V,hv,no,len⟩ := cut.covers x (law.1 S (inc i) (Finset.mem_sdiff.mp hx).1)
  have hits := MarkedPairCount20258.hits G V P (v:=o) (fun t _ => by
    apply (Finset.card_le_card _).trans (pair t x)
    intro U hu
    obtain ⟨u,h⟩ := Finset.mem_filter.mp hu
    obtain ⟨v,k⟩ := Finset.mem_filter.mp u
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨v,h⟩,k⟩)
  rw [Finset.filter_true_of_mem] at hits
  · exact hits.trans (Nat.mul_le_mul_right o len)
  intro U hu
  obtain ⟨j,z⟩ := Finset.mem_filter.mp hu
  have ne : V≠U := by rintro rfl; exact no (Finset.mem_sdiff.mp z).1
  obtain ⟨y,hy⟩ := isAP_nonempty (law.2 V (actual_sparse_membership.mp hv).1 U (inc j) ne)
  obtain ⟨yv,yu⟩ := Finset.mem_inter.mp hy
  refine ⟨y,Finset.mem_inter.mpr ⟨yv,?_⟩⟩
  by_contra miss
  exact no ((Finset.card_le_one.mp (few U j) y (Finset.mem_sdiff.mpr ⟨yu,miss⟩) x z) ▸ yv)

private theorem stride (law : Legal (Ground n) F) (cut : Cut n F m c T) (inF : A⊆F)
    (pos : 0<d) (fits : d*a<n) (big : 2≤a)
    (core : ∀ S∈A,MaximumAPCore S (P S)) (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S))
    (large : ∀ S∈A,a+1≤(P S).card) (few : ∀ S∈A,(S\P S).card≤1) :
    (∑ S∈A,(S\P S).card)+(∑ x∈Ground n,loss n a 1 d (zone F x).card)≤
      n*occupancy n a 1 d+(m+8)*occupancy n a 1 d := by
  have apos : 0<a := by omega
  classical
  have legal : Legal (Ground n) A := ⟨fun S hs => law.1 S (inF hs),
    fun S hs T ht => law.2 S (inF hs) T (inF ht)⟩
  have pair := (GradeContact.occupy legal pos fits apos core step large few).1
  have charge := outer law cut inF few pair
  have subP (S) (hs : S∈A) := (core S hs).1.trans (legal.1 S hs)
  have nt (S) (hs : S∈A) := isAP_nonempty (core S hs).2.1
  have line {S} (hs : S∈A) {t} (ht : t∈P S) : APAt (d:ℤ) t (P S) := by
    obtain ⟨p,ap⟩ := step S hs
    exact apAt_rebase ap ht
  obtain ⟨f,l⟩ := GradeSolo.lines subP step
  have sys : GradeSolo.System (Ground n) A P := by
    refine ⟨subP,nt,?_,few,?_⟩
    · intro S hs T ht
      by_cases eq : S=T
      · subst T; simpa using (nt S hs).mono (core S hs).1
      exact isAP_nonempty (legal.2 S hs T ht eq)
    intro S hs T ht x hx xt
    have ne : S≠T := by rintro rfl; exact (Finset.mem_sdiff.mp hx).2 xt
    rcases (P S∩P T).eq_empty_or_nonempty with e|⟨y,hy⟩
    · simp [e]
    obtain ⟨ys,yt⟩ := Finset.mem_inter.mp hy
    have cap := MarkedCoreEnds20258.marked_overlap legal hs ht ne
      (maximum_core_is_maximal (core S hs)) (core T ht).1 (line hs ys) (line ht yt)
      hx ((core T ht).1 xt) (few S hs) (by decide : 2≤2) (fun _ => StepClass208.ratio_two)
      (fun U hu i => (core S hs).2.2 U i hu)
    simp only [Nat.reduceSub,Nat.div_one] at cap
    omega
  rw [ResidualPool208.incidence_identity A (Ground n) (fun S => S\P S)
    (fun S hs => Finset.sdiff_subset.trans (legal.1 S hs)),←Finset.sum_add_distrib]
  conv_rhs => lhs; lhs; rw [←ground_card n]
  apply GradeSolo.count sys l _ charge
  intro x hx B hb t pt
  have base : B.card≤occupancy n a 1 d := by
    apply (Finset.card_le_card ?_).trans (pair t x)
    intro S hs
    obtain ⟨s,m⟩ := Finset.mem_filter.mp (hb hs)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨s,pt S hs⟩,m⟩
  let I := zone F x
  let w := I.card
  have hit : x∈I := Finset.mem_insert_self ..
  have pw : 0<w := Finset.card_pos.mpr ⟨_,hit⟩
  have one : blocked n a 1 d w → B.card=0 := by
    intro ban
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem ?_)
    intro S hs
    obtain ⟨m,mark⟩ := Finset.mem_filter.mp (hb hs)
    exact absent law (inF m) pos fits (core S m) (line m (pt S hs)) (pt S hs) (large S m)
      (few S m) mark (Finset.mem_filter.mpr ⟨hx,ban⟩)
  have two : 2*1+2<2*a → (n-w)/(2*a-2*1-2)<d → B.card≤1 := by
    intro ha more
    apply Finset.card_le_one.mpr
    intro S hS T hT
    obtain ⟨s,m⟩ := Finset.mem_filter.mp (hb hS)
    obtain ⟨u,v⟩ := Finset.mem_filter.mp (hb hT)
    by_contra ne
    have left := missed law (inF s) (core S s) (line s (pt S hS)) (large S s) (few S s) m
    have right := missed law (inF u) (core T u) (line u (pt T hT)) (large T u) (few T u) v
    have cap := MarkedCoreEnds20258.marked_overlap legal s u ne (maximum_core_is_maximal (core S s))
      (core T u).1 (line s (pt S hS)) (line u (pt T hT)) m (Finset.mem_sdiff.mp v).1 (few S s)
      (by decide : 2≤2) (fun _ => StepClass208.ratio_two) (fun U hu i => (core S s).2.2 U i hu)
    simp only [Nat.reduceSub,Nat.div_one] at cap
    have room := outside pw pos (legal.1 S s ((core S s).1 (pt S hS)))
      (Finset.union_subset ((core S s).1.trans (legal.1 S s)) ((core T u).1.trans (legal.1 T u))) (by
        intro z hz
        rcases Finset.mem_union.mp hz with h|h
        · exact apAt_dvd_sub (line s (pt S hS)) (pt S hS) h
        · exact apAt_dvd_sub (line u (pt T hT)) (pt T hT) h)
      (zone_sub law hx) le_rfl (zone_segment F x)
    have bound := SpanWindow.joint (zone_segment F x) (line s (pt S hS)) (line u (pt T hT))
      (large S s) (large T u) (by omega) left right
    have q := (Nat.div_lt_iff_lt_mul (by omega : 0<2*a-2*1-2)).mp more
    rw [Nat.mul_comm] at q
    have := (Nat.div_lt_iff_lt_mul pos).mpr q
    dsimp [I,w] at *
    omega
  have sec : d≤second n a 1 ↔ d*(2*a-min 1 (a/2))<n := by
    unfold second
    rw [Nat.le_div_iff_mul_le (by have := min_le_right 1 (a/2); omega)]
    omega
  have solo : 1≤occupancy n a 1 d := by simp [occupancy,fits]
  have both (h : d≤second n a 1) : occupancy n a 1 d=2 := by simp [occupancy,fits,sec.mp h]
  change B.card+loss n a 1 d w≤_
  unfold loss
  split
  · next h =>
    have := one h
    split
    · next i => have := both i.2.2; omega
    · omega
  · split
    · next h => have := two h.1 h.2.1; have := both h.2.2; omega
    · omega

/-- Use the new price for every occurrence of a single exterior point. -/
theorem discount_one (law : Legal (Ground n) F) (cut : Cut n F m c T) (inF : A⊆F)
    (big : 2≤a)
    (large : ∀ S∈A,a+1≤MaxAPSize S)
    (few : ∀ S∈A,Defect S≤1) (r w : ℕ) :
    100*(w*(∑ S∈A,Defect S))+
      credit n a 1 r w*(StepAP F 1).card≤priceOne n a 1 r w m := by
  have pos : 0<a := by omega
  apply costOne law
  classical
  have legal : Legal (Ground n) A := ⟨fun S hs => law.1 S (inF hs),fun S hs T ht => law.2 S (inF hs) T (inF ht)⟩
  obtain ⟨P,step,chosen⟩ := FarJoint112.exists_maximum_core_selection
    (F:=A) (fun S hs => Finset.card_pos.mp (by have := large S hs; have := maxAPSize_le_card S; omega))
  have card (S : Finset ℤ) (hs : S∈A) : (P S).card=MaxAPSize S := by
    have h := (chosen S hs).1
    exact le_antisymm (AP_card_le_max h.2.1 h.1) (Finset.sup_le (fun R hr =>
      h.2.2 R (Finset.mem_powerset.mp (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2))
  have remnant (S : Finset ℤ) (hs : S∈A) : (S\P S).card=Defect S := by
    rw [Finset.card_sdiff_of_subset (chosen S hs).1.1,card S hs]; rfl
  have len (S : Finset ℤ) (hs : S∈A) : a+1≤(P S).card := by
    rw [card S hs]
    exact large S hs
  let D := Finset.Icc 1 ((n-1)/a)
  have maps (S : Finset ℤ) (hs : S∈A) : step S∈D := by
    obtain ⟨p,ap⟩ := (chosen S hs).2
    have h := single (legal.1 S hs) (chosen S hs).1 (chosen S hs).2 (len S hs)
    have := ap.1
    exact Finset.mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le pos).mpr (by omega)⟩
  let C := fun d => A.filter (fun S => step S=d)
  let A0 := fun d => n-(barrier F n a 1 d).card
  have point (d) (hd : d∈D) :
      (∑ S∈C d,Defect S)+(∑ x∈Ground n,loss n a 1 d (zone F x).card)≤
        n*occupancy n a 1 d+(m+8)*occupancy n a 1 d := by
    have lim := (Nat.le_div_iff_mul_le pos).mp (Finset.mem_Icc.mp hd).2
    have fits : d*a<n := by
      have := Nat.mul_pos (Finset.mem_Icc.mp hd).1 pos
      omega
    have inc : C d⊆A := Finset.filter_subset _ _
    have eq : (∑ S∈C d,Defect S)=∑ S∈C d,(S\P S).card :=
        Finset.sum_congr rfl (fun S hs => (remnant S (inc hs)).symm)
    rw [eq]
    exact stride law cut (inc.trans inF) (Finset.mem_Icc.mp hd).1 fits big
      (fun S hs => (chosen S (inc hs)).1)
      (fun S hs => by rw [←(Finset.mem_filter.mp hs).2]; exact (chosen S (inc hs)).2)
      (fun S hs => len S (inc hs))
      (fun S hs => (remnant S (inc hs)).le.trans (few S (inc hs)))
  have cost := Finset.sum_le_sum point
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at cost
  rw [Finset.sum_fiberwise_of_maps_to maps Defect] at cost
  have all : (∑ d∈D,A0 d)+(∑ d∈D,(barrier F n a 1 d).card)=n*((n-1)/a) := by
    rw [←Finset.sum_add_distrib]
    have eq (d) : A0 d+(barrier F n a 1 d).card=n :=
      Nat.sub_add_cancel ((Finset.card_filter_le ..).trans_eq (ground_card n))
    simp only [eq,Finset.sum_const,smul_eq_mul,D,Nat.card_Icc,Nat.add_sub_cancel,Nat.mul_comm]
  dsimp only [D] at cost all
  rw [VisibleWindow.occupied pos,Finset.sum_comm (t:=Ground n)] at cost
  rw [denial] at all
  simp_rw [←count pos] at cost
  have denied := Nat.mul_le_mul_left r (show (∑ x∈Ground n,denied n a 1 (zone F x).card)≤
    n*((n-1)/a) by omega)
  rw [Nat.mul_assoc 100 (m+8)]
  omega

end JSP233.GradeOmit
