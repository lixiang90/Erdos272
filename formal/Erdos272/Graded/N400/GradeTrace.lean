module

public import Erdos272.Graded.N400.GradeResidue
import all Erdos272.Counting.N900.ReachWitness

@[expose] public section
namespace JSP233.GradeTrace
open StarCompletion WitnessInterval43 RestrictedWitness44 Straddling47 APGeometry
open PrivatePairExistence LongTerminal35
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

variable {N k : ℕ} {c b p : ℤ} {P S : Finset ℤ} {F : Finset (Finset ℤ)}

/-- When p is the nearest meeting with a crossing progression, the
segment from c to p has fewer than k steps. Traversing k steps back
from p would otherwise give a nearer meeting. -/
private theorem short_segment (ap : APAt (k:ℤ) b P) (cross : StraddlesRoot c P)
    (hp : p∈P) (least : ∀ x∈S∩P, Distance c p≤Distance c x)
    {d : ℕ} (pos : 0<d) (dv : d∣Distance c p) (seg : Segment c p d⊆S) :
    Distance c p<k*d := by
  obtain ⟨hk,l,r,mem⟩ := ap
  obtain ⟨⟨y,hy,yl⟩,z,hz,zr⟩ := cross
  have ly := (mem y).mp hy
  have rz := (mem z).mp hz
  obtain ⟨pl,pr,pb⟩ := (mem p).mp hp
  have h : 0<(k:ℤ)*d := mul_pos hk (by omega)
  by_contra! no
  unfold Distance at no
  have kn : (k:ℤ)*d≤((p-c).natAbs:ℤ) := by exact_mod_cast no
  let x := if c<p then p-(k:ℤ)*d else p+(k:ℤ)*d
  have near : x∈Finset.Icc (min c p) (max c p) := by
    unfold x; split <;> apply Finset.mem_Icc.mpr <;> omega
  have dx : (k:ℤ)∣x-b := by
    unfold x; split
    · rw [sub_right_comm]; exact dvd_sub pb (dvd_mul_right ..)
    rw [add_sub_right_comm]; exact dvd_add pb (dvd_mul_right ..)
  have pin : x∈P := (mem x).mpr ⟨by have := Finset.mem_Icc.mp near; omega,
    by have := Finset.mem_Icc.mp near; omega,dx⟩
  have div := (nat_divides_distance_iff d c p).mp dv
  have xin : x∈S := by
    apply seg
    refine Finset.mem_filter.mpr ⟨near,?_⟩
    unfold x; split
    · rw [sub_right_comm]; exact dvd_sub div (dvd_mul_left ..)
    rw [add_sub_right_comm]; exact dvd_add div (dvd_mul_left ..)
  have q := least x (Finset.mem_inter.mpr ⟨xin,pin⟩)
  unfold Distance at q
  unfold x at q
  split at q <;> omega

private def slots (c p : ℤ) (k : ℕ) :=
  (Finset.Ico 2 k).image fun q => Distance c p/q

private theorem slots_mem {d D : ℕ} (_pos : 0<d) (dvd : d∣D)
    (lt : d<D) (small : D<k*d) : ∃ q∈Finset.Ico 2 k, D=d*q ∧ D/q=d := by
  obtain ⟨q,rfl⟩ := dvd
  have low : 2≤q := by
    by_contra! no
    have h := Nat.mul_le_mul_left d (show q≤1 by omega)
    omega
  have up : q<k := by
    by_contra! no
    exact small.not_ge (by rw [mul_comm k]; exact Nat.mul_le_mul_left _ no)
  exact ⟨q,Finset.mem_Ico.mpr ⟨low,up⟩,rfl,Nat.mul_div_cancel _ (by omega)⟩

private theorem split_cost (law : Legal (Ground N) F)
    (ap : APAt (k:ℤ) b P) (cross : StraddlesRoot c P)
    (out : c∉P) (root : ∀ S∈F,c∈S) (anchor : Finset ℤ → ℤ)
    (meet : ∀ S∈F,anchor S∈S∩P)
    (least : ∀ S∈F,∀ x∈S∩P, Distance c (anchor S)≤Distance c x)
    (covered : ∀ S∈F,AllCovered S c (anchor S))
    (bad : ∀ S∈F,¬IsAP (Trace S c (anchor S))) :
    F.card≤P.card*(k-2).choose 2 := by
  let X := {S // S∈F}
  let a (s:X) := anchor s.val
  have codes (s:X) : ∃ d e,0<d ∧ 0<e ∧ d∣Distance c (a s) ∧ e∣Distance c (a s) ∧
      IncompatibleCode s.val c (a s) d e :=
    actual_incompatible_trace_code (root _ s.property) (covered _ s.property) (bad _ s.property)
  choose d e hd he dd de code using codes
  have right (s:X) : ¬e s∣d s := by
    apply ReachWitness.incomparable (he s) (S:=s.val) (c:=c) (p:=a s)
    exact ⟨(code s).2.1,(code s).1,by rw [Finset.union_comm]; exact (code s).2.2⟩
  let U := P.sigma fun p => (slots c p k).powersetCard 2
  let f (s:X) : Σ _ : ℤ,Finset ℕ := ⟨a s,{d s,e s}⟩
  have mem (s:X) (_:s∈Finset.univ) : f s∈U := by
    have ha := (Finset.mem_inter.mp (meet _ s.property)).2
    have left := ReachWitness.incomparable (hd s) (code s)
    have ne : d s≠e s := fun eq => left (dvd_of_eq eq)
    have inc {u : ℕ} (hu : 0<u) (du : u∣Distance c (a s))
        (neq : u≠Distance c (a s)) (seg : Segment c (a s) u⊆s.val) : u∈slots c (a s) k := by
      have gt : 0<Distance c (a s) := Int.natAbs_pos.mpr (sub_ne_zero.mpr
        (show a s≠c from fun e => out (e ▸ ha)))
      obtain ⟨q,hq,_,eq⟩ := slots_mem hu du ((Nat.le_of_dvd gt du).lt_of_ne neq)
        (short_segment ap cross ha (least _ s.property) hu du seg)
      exact Finset.mem_image.mpr ⟨q,hq,eq⟩
    exact Finset.mem_sigma.mpr ⟨ha,Finset.mem_powersetCard.mpr ⟨Finset.insert_subset
      (inc (hd s) (dd s) (fun h => right s (h.symm ▸ de s)) (code s).1)
      (Finset.singleton_subset_iff.mpr
        (inc (he s) (de s) (fun h => left (h.symm ▸ dd s)) (code s).2.1)),by simp [f,ne]⟩⟩
  have inj : Function.Injective f := by
    intro s t h
    have same : a s=a t := congrArg Sigma.fst h
    have pair : ({d s,e s}:Finset ℕ)={d t,e t} := congrArg (fun q : Σ _ : ℤ,Finset ℕ => q.2) h
    have sub {u} (hu : u∈({d s,e s}:Finset ℕ)) : Segment c (a s) u⊆t.val := by
      rw [same]
      rw [pair] at hu
      rcases Finset.mem_insert.mp hu with eq|eq
      · rw [eq]; exact (code t).1
      rw [Finset.mem_singleton.mp eq]; exact (code t).2.1
    exact Subtype.ext (actual_trace_code_private law s.property t.property (code s)
      (sub (by simp)) (sub (by simp)))
  have size := Finset.card_le_card_of_injOn f mem inj.injOn
  have each (p) (_ : p∈P) : ((slots c p k).powersetCard 2).card≤(k-2).choose 2 := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose 2 (by simpa using
      (show (slots c p k).card≤(Finset.Ico 2 k).card from Finset.card_image_le))
  have total := Finset.sum_le_sum each
  simpa [X,U,Finset.card_sigma,smul_eq_mul] using size.trans ((Finset.card_sigma ..).le.trans total)

private theorem congruence (ap : APAt (k:ℤ) b P) (cross : StraddlesRoot c P)
    (out : c∉P) (hp : p∈P) : ¬(k:ℤ)∣p-c := by
  obtain ⟨_,_,_,mem⟩ := ap
  obtain ⟨⟨y,hy,h⟩,x,hx,g⟩ := cross
  intro div
  have z := dvd_sub ((mem p).mp hp).2.2 div
  rw [show p-b-(p-c)=c-b by omega] at z
  exact out ((mem c).mpr ⟨((mem y).mp hy).1.trans h.le,g.le.trans ((mem x).mp hx).2.1,z⟩)

private theorem on_grid (hc : c∈Ground N) (hs : S⊆Ground N) (hp : p∈S∩P)
    (root : c∈S) (out : c∉P) (bad : ¬IsAP S) (ap : APAt (k:ℤ) b P)
    (cross : StraddlesRoot c P) (least : ∀ x∈S∩P, Distance c p≤Distance c x)
    (cover : AllCovered S c p) (trace : IsAP (Trace S c p))
    (skip : ∀ z,¬IntrinsicPair c S {p,z}) :
    ∃ a z,IntrinsicPair c S {a,z} ∧ Distance c a∣Distance c z ∧
      Distance c a∈Finset.Icc 1 ((N-1)/2) ∧ (k=3 → ¬3∣Distance c a ∧ 2*a-c∈P) := by
  obtain ⟨sp,pp⟩ := Finset.mem_inter.mp hp
  have ne : p≠c := fun e => out (e ▸ pp)
  obtain ⟨d,pos,div,hT,grid⟩ := actual_AP_trace_forces_grid root sp ne cover trace
  have seg : Segment c p d⊆S :=
    (actual_segment_subset_AP hT (Finset.mem_inter.mpr ⟨root,Finset.mem_Icc.mpr
      ⟨min_le_left ..,le_max_left ..⟩⟩) (Finset.mem_inter.mpr ⟨sp,Finset.mem_Icc.mpr
      ⟨min_le_right ..,le_max_right ..⟩⟩)).trans Finset.inter_subset_left
  have le := Nat.le_of_dvd (show 0<Distance c p from Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)) div
  let a := if c<p then c+(d:ℤ) else c-d
  have ha : a∈S := by
    apply seg
    apply Finset.mem_filter.mpr
    unfold Distance at le
    unfold a; split <;> constructor
    all_goals first | apply Finset.mem_Icc.mpr; omega | simp
  have eq : Distance c a=d := by unfold a Distance; split <;> omega
  have pair : ∃ z,IntrinsicPair c S {a,z} := by
    have near (x) (hx : x∈S) (nx : x≠c) : d≤Distance c x :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr nx)) (grid x hx)
    unfold a at ha ⊢
    split at ha
    · rw [ite_eq_left (by omega : c<p)]
      apply actual_right_neighbor_witness root bad ha (by omega)
      intro x hx xl
      have := near x hx xl.ne'
      unfold Distance at this
      omega
    rw [ite_eq_right (by omega : ¬c<p)]
    apply actual_left_neighbor_witness root bad ha (by omega)
    intro x hx xl
    have := near x hx xl.ne
    unfold Distance at this
    omega
  obtain ⟨z,hz⟩ := pair
  have lt : d<Distance c p := le.lt_of_ne (by
    intro e
    have h : a=p := by unfold a; unfold Distance at e; split <;> omega
    exact skip z (h ▸ hz))
  obtain ⟨q,hq,num,_⟩ := slots_mem pos div lt (short_segment ap cross pp least pos div seg)
  have bounds := Finset.mem_Ico.mp hq
  refine ⟨a,z,hz,?_,?_,?_⟩
  · rw [eq]; exact grid z (hz.2.2.1 (by simp))
  · have lower := Nat.mul_le_mul_left d bounds.1
    have cg := (mem_ground N c).mp hc
    have pg := (mem_ground N p).mp (hs sp)
    rw [eq,Finset.mem_Icc]
    unfold Distance at num
    omega
  intro three
  have hq2 : q=2 := by omega
  rw [hq2] at num
  have diff := congruence ap cross out pp
  rw [three] at diff
  norm_num at diff
  unfold Distance at num
  rw [eq,show 2*a-c=p by unfold a; split <;> omega]
  exact ⟨by omega,pp⟩

private def lattice (N : ℕ) (c : ℤ) (d : ℕ) :=
  ((Ground N).filter (fun z => (d:ℤ)∣z-c)).erase c

private theorem lattice_bound (hc : c∈Ground N) {d : ℕ} (pos : 0<d) :
    (lattice N c d).card≤(N-1)/d := by
  let A := (Ground N).filter (fun z => (d:ℤ)∣z-c)
  have mem : c∈A := Finset.mem_filter.mpr ⟨hc,by simp⟩
  have sub : A⊆Finset.Icc 1 (N:ℤ) := by
    rw [←StarBoundConcrete30.ground_eq_Icc]; exact Finset.filter_subset _ _
  have ap : APAt (d:ℤ) c A := by
    refine ⟨by omega,1,N,?_⟩
    intro z
    simp only [A,Finset.mem_filter,mem_ground,and_assoc]
  have span := apAt_card_span ap ⟨c,mem⟩ sub
  have num : (lattice N c d).card+1=A.card := Finset.card_erase_add_one mem
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [mul_comm]
  have aux : ((A.card:ℤ)-1)=((lattice N c d).card:ℤ) := by omega
  rw [aux] at span
  exact_mod_cast (show (d:ℤ)*(lattice N c d).card≤((N-1:ℕ):ℤ) by
    linarith only [span,show (N:ℤ)-1≤((N-1:ℕ):ℤ) by omega])

private def signs (k d : ℕ) : Finset Bool :=
  if k=3 then if 3∣d then ∅ else {false} else Finset.univ

def toll (n k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => toll n k i +
    (if k=3 then if 3∣i+1 then 0 else 1 else 2)*((n-1)/(i+1))

private theorem toll_eq (n k j : ℕ) :
    (∑ d∈Finset.Icc 1 j,(signs k d).card*((n-1)/d))=toll n k j := by
  induction j with
  | zero => simp [toll]
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1≤j+1),ih,toll]
    unfold signs
    split_ifs <;> simp

private theorem grid_cost (hc : c∈Ground N) (law : Legal (Ground N) F)
    (ap : APAt (k:ℤ) b P)
    (data : ∀ S∈F,∃ a z,IntrinsicPair c S {a,z} ∧ Distance c a∣Distance c z ∧
      Distance c a∈Finset.Icc 1 ((N-1)/2) ∧ (k=3 → ¬3∣Distance c a ∧ 2*a-c∈P))
    (root : ∀ S∈F,c∈S) : F.card≤toll N k ((N-1)/2) := by
  let X := {S // S∈F}
  choose a z pair div size special using fun s:X => data _ s.property
  let D := Finset.Icc 1 ((N-1)/2)
  let U := D.sigma fun d => (signs k d) ×ˢ (lattice N c d)
  let tag (s:X) := if k=3 then false else decide (c≤a s)
  let f (s:X) : Σ _ : ℕ,Bool×ℤ := ⟨Distance c (a s),tag s,z s⟩
  have mem (s:X) (_:s∈Finset.univ) : f s∈U := by
    refine Finset.mem_sigma.mpr ⟨size s,Finset.mem_product.mpr ⟨?_,?_⟩⟩
    · by_cases e : k=3
      · simp [f,tag,signs,e,(special s e).1]
      simp [f,signs,e]
    have ne : z s≠c := by intro e; exact (pair s).2.1 (by simp [e])
    exact Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr
      ⟨law.1 _ s.property ((pair s).2.2.1 (by simp [f])),(nat_divides_distance_iff ..).mp (div s)⟩⟩
  have inj : Function.Injective f := by
    intro s t eq
    have d : Distance c (a s)=Distance c (a t) := congrArg Sigma.fst eq
    have side : tag s=tag t := congrArg (fun r : Σ _ : ℕ,Bool×ℤ => r.2.1) eq
    have last : z s=z t := congrArg (fun r : Σ _ : ℕ,Bool×ℤ => r.2.2) eq
    have same : a s=a t := by
      by_cases three : k=3
      swap
      · exact distance_side_injective d (by simpa [tag,three] using side)
      obtain ⟨not3,h⟩ := special s three
      obtain ⟨_,_,_,step⟩ := ap
      have m := dvd_sub ((step _).mp h).2.2 ((step _).mp (special t three).2).2.2
      rw [three] at m
      norm_num at m
      unfold Distance at not3 d
      omega
    exact Subtype.ext (actual_intrinsic_member_eq law s.property t.property (root _ s.property)
      (root _ t.property) (pair s) (by rw [same,last]; exact (pair t).2.2.1))
  have count := Finset.card_le_card_of_injOn f mem inj.injOn
  rw [←toll_eq]
  have bound (d) (hd : d∈D) := Nat.mul_le_mul_left (signs k d).card
    (lattice_bound hc (show 0<d from (Finset.mem_Icc.mp hd).1))
  simp only [U,X,Finset.card_sigma,Finset.card_product,Finset.card_univ,Fintype.card_coe] at count
  exact count.trans (Finset.sum_le_sum bound)

/-- The bad members are charged either to a pair of short segments
at one point of P or to a private pair on a grid through c. -/
theorem exceptions (hc : c∈Ground N) (law : Legal (Ground N) F)
    (ap : APAt (k:ℤ) b P) (cross : StraddlesRoot c P) (out : c∉P) :
    (BadMembers F c P).card≤P.card*(k-2).choose 2+toll N k ((N-1)/2) := by
  let B := BadMembers F c P
  have sub : B⊆F := Finset.filter_subset _ _
  have leg {A : Finset (Finset ℤ)} (inc : A⊆B) : Legal (Ground N) A :=
    ⟨fun S hs => law.1 S (sub (inc hs)),fun S hs T ht => law.2 S (sub (inc hs)) T (sub (inc ht))⟩
  have entry {S} (h : S∈B) := (Finset.mem_filter.mp h).2
  have pick (S) (hs : S∈B) : ∃ p∈S∩P, ∀ x∈S∩P,Distance c p≤Distance c x := by
    obtain ⟨p,hp⟩ := (entry hs).2.2.1
    obtain ⟨x,y⟩ := Finset.mem_inter.mp hp
    exact Finset.exists_min_image _ (Distance c) ⟨p,Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp x).2,y⟩⟩
  choose! a meet least using pick
  have skip (S) (hs : S∈B) (z) : ¬IntrinsicPair c S {a S,z} := fun h =>
    Finset.disjoint_left.mp ((entry hs).2.2.2 _ h) (by simp) (Finset.mem_inter.mp (meet S hs)).2
  have covered (S) (hs : S∈B) : AllCovered S c (a S) := by
    obtain ⟨x,y⟩ := Finset.mem_inter.mp (meet S hs)
    exact all_covered_of_no_witness_at (entry hs).1 x (fun eq => out (eq ▸ y)) (skip S hs)
  let q (S : Finset ℤ) := ¬IsAP (Trace S c (a S))
  have card : (B.filter q).card+(B.filter fun S => ¬q S).card=B.card :=
    Finset.card_filter_add_card_filter_not _
  change B.card≤_
  rw [←card]
  apply Nat.add_le_add
  · exact split_cost (leg (Finset.filter_subset _ _)) ap cross out
      (fun _ h => (entry (Finset.mem_filter.mp h).1).1) a
      (fun _ h => meet _ (Finset.mem_filter.mp h).1) (fun _ h => least _ (Finset.mem_filter.mp h).1)
      (fun _ h => covered _ (Finset.mem_filter.mp h).1) (fun _ h => (Finset.mem_filter.mp h).2)
  apply grid_cost hc (leg (Finset.filter_subset _ _)) ap _
    (fun _ h => (entry (Finset.mem_filter.mp h).1).1)
  intro S hs
  obtain ⟨h,j⟩ := Finset.mem_filter.mp hs
  exact on_grid hc (law.1 S (sub h)) (meet S h) (entry h).1 out (entry h).2.1 ap cross
    (least S h) (covered S h) (not_not.mp j) (skip S h)

end JSP233.GradeTrace
