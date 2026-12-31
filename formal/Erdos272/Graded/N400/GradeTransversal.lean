module

public import Erdos272.Graded.N400.GradeShared
public import Erdos272.Graded.N400.GradeLong
import all Erdos272.Graded.N400.GradeLong
import all Erdos272.Graded.N400.GradeShared
public import Erdos272.Certificates.N699.CenterGrid

@[expose] public section
namespace JSP233.GradeWindow
open StarCompletion PrivatePairExistence IntrinsicTriples208 SparseSmall39
open APClasses88404 APClassFrame88404 ResidueCapacity20258 ResidueJoint20258
open ProgressionLengths20258 ProgressionPartition20258 StrideQuotients20258
open CenterFill (fits grid)
open APShadowCapacity16858
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

/-- An avoiding transversal gives a second prescribed point in each
short progression through the root. Count positions at each length. -/
theorem short_lines {d : ℕ} {c : ℤ} {A : Finset (Finset ℤ)} {T : Finset ℤ}
    (out : c∉T) (data : ∀ S∈A, IsAP S ∧ c∈S ∧ S.card≤d ∧ (S∩T).Nonempty) :
    A.card≤T.card*(∑ i∈Finset.range (d+1),i.choose 2) := by
  let row (x : ℤ) (i : ℕ) := A.filter fun S => x∈S ∧ S.card=i
  have bound (x) (hx : x∈T) (i : ℕ) : (row x i).card≤ i.choose 2 := by
    have hit (S) (hs : S∈row x i) : IsAP S ∧ c∈S ∧ x∈S ∧ i≤S.card ∧ S.card≤ i := by
      obtain ⟨mem,left,eq⟩ := Finset.mem_filter.mp hs
      exact ⟨(data S mem).1,(data S mem).2.1,left,eq.ge,eq.le⟩
    have ne : c≠x := fun e => out (e.symm ▸ hx)
    rw [←Nat.mul_one (i.choose 2),show 1=i+1-i by omega]
    rcases lt_or_gt_of_ne ne with h|h
    · exact GradeShared.progressions h hit
    apply GradeShared.progressions h
    intro S hs
    obtain ⟨ap,a,b,sz⟩ := hit S hs
    exact ⟨ap,b,a,sz⟩
  have cover : A⊆T.biUnion (fun x => (Finset.range (d+1)).biUnion (row x)) := by
    intro S hs
    obtain ⟨_,_,sz,x,hx⟩ := data S hs
    obtain ⟨mem,inside⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_biUnion.mpr ⟨x,inside,Finset.mem_biUnion.mpr
      ⟨S.card,Finset.mem_range.mpr (Nat.lt_succ_of_le sz),Finset.mem_filter.mpr ⟨hs,mem,rfl⟩⟩⟩
  apply (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans _)
  rw [←smul_eq_mul,←Finset.sum_const]
  exact Finset.sum_le_sum fun x hx =>
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => bound x hx i)

/-- Inclusive upper end of the forced rooted prefix. -/
def reach (n : ℕ) := n/11-1

private def initial (n : ℕ) := if n=401 then 34 else reach n

private def test (n : ℕ) := decide (fits n n 4 (height n) 0
  ((height n-1)*DegreeBudget n (initial n)+height n*(initial n*10)))

private theorem chunk {n k : ℕ}
    (a : (List.range' n 20).all test=true) (b : (List.range' (n+20) k).all test=true) :
    (List.range' n (k+20)).all test=true := by
  rw [Nat.add_comm k, ← List.range'_append_1, List.all_append, a, b]
  decide

private theorem numerics : (List.range' 400 297).all test=true := by
  iterate 14 (apply chunk; · as_aux_lemma => decide +kernel)
  decide +kernel

/-- The minimum length matters only for progressions. Retaining the
other short members lets each of them contribute a private triple. -/
private theorem shadow {n h : ℕ} {G : Finset (Finset ℤ)} (lo : 400≤n)
    (law : Legal (Ground n) G) (rate : (n+1)/2≤h)
    (long : ∀ d, ∀ S∈StepAP G d, 4<S.card) :
    6000000*(h*(∑ d∈steps,(StepAP G d).card)+(∑ S∈G,(Pool S).card)) ≤
      CenterFill.base n 4 h 0+6000000*0*(StepAP G 1).card := by
  have first : 1≤n := by omega
  have second : 2≤n := by omega
  have paid := Finset.sum_le_sum (s:=steps) (fun d hd =>
    CenterFill.charge (p:=0) first hd law (by omega : 0+(n+1)/2≤h) (long d))
  simp only [Nat.cast_zero,mul_zero,zero_mul,ite_self,add_zero] at paid
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum] at paid
  have cap := (Rat.cast_le (K:=ℝ)).mpr (ResidueCapacity20258.actual_capacity first law)
  push_cast at cap
  rw [APResidual208.cast_choose_three] at cap
  apply (Nat.cast_le (α:=ℝ)).mp
  unfold CenterFill.base
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sum,Nat.cast_sub first,
    Nat.cast_sub second,Nat.cast_one,Nat.cast_ofNat,mul_zero,zero_mul,add_zero]
  linarith only [paid,cap]

private theorem improve {N s h u : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (lo : 400≤N) (hi : N≤696) (law : Legal (Ground N) F) (bad : B N<F.card)
    (root : ∀ S∈F, S.card≤cutoff N → c∈S)
    (minS : ∀ S∈Avoiders F c, s≤S.card) (size : 4≤s ∧ s≤549)
    (hp : (N+1)/2≤h) (val : h≤UniformNumeric84364.value s)
    (ok : fits N N 4 h 0 ((h-1)*DegreeBudget N u+h*(u*10))) :
    ∀ T∈Avoiders F c, u<T.card := by
  intro T ht
  by_contra! small
  obtain ⟨mem,out⟩ := Finset.mem_filter.mp ht
  let A := (F.filter IsAP).filter fun S => S.card≤4
  let G := F\A
  have low : 4≤cutoff N := by unfold cutoff; split <;> omega
  have inc : A⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have card : A.card≤u*10 := by
    apply le_trans (short_lines (d:=4) out _) (Nat.mul_le_mul small (by decide))
    intro S hs
    obtain ⟨ap,sz⟩ := Finset.mem_filter.mp hs
    have key := root S (inc hs) (sz.trans low)
    exact ⟨(Finset.mem_filter.mp ap).2,key,sz,isAP_nonempty (law.2 S (inc hs) T mem
      (by rintro rfl; exact out key))⟩
  have del : G.card+A.card=F.card := Finset.card_sdiff_add_card_eq_card inc
  have sub : G⊆F := Finset.sdiff_subset
  have legal : Legal (Ground N) G :=
    ⟨fun S hs => law.1 S (sub hs),fun S hs U hu => law.2 S (sub hs) U (sub hu)⟩
  have long (d) (S) (hs : S∈StepAP G d) : 4<S.card := by
    have inG := subset G d hs
    exact lt_of_not_ge fun sz => (Finset.mem_sdiff.mp inG).2
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sub inG,is_ap hs⟩,sz⟩)
  let H := CrookedMembers G
  have cut : (H.filter fun S => c∈S).card≤DegreeBudget N u := by
    apply (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ sub))).trans
    exact (MixedOmitter20258.actual_degree law mem out).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono small))
  have each (S) (hs : S∈H) : h≤(Pool S).card+(if c∈S then h-1 else 0) := by
    obtain ⟨m,cr⟩ := Finset.mem_filter.mp hs
    split
    · have := GradeAvoiders.one_triple (by omega : N≤2^18) (legal.1 S m) cr
        (SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) (sub m))
      omega
    next miss =>
      rw [Nat.add_zero]
      exact UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S m) cr size.1 size.2
        (minS S (Finset.mem_filter.mpr ⟨sub m,miss⟩)) val
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm H.card,Finset.sum_add_distrib,←Finset.sum_filter,
    Finset.sum_const,smul_eq_mul,Nat.mul_comm _ (h-1)] at sum
  have charge := sum.trans (Nat.add_le_add
    (Finset.sum_le_sum_of_subset (show H⊆G from Finset.filter_subset _ _)) (Nat.mul_le_mul_left _ cut))
  have width := steps_in_ground (by omega : 62≤N)
  have aps := actual_AP_partition (k:=4) (by omega) legal steps width
    (fun d _ S hs => long d S hs)
  rw [←compact_tail_eq (a:=40) (by omega) width] at aps
  have split : (G.filter IsAP).card+H.card+A.card=F.card := by
    rw [show (G.filter IsAP).card+H.card=G.card from Finset.card_filter_add_card_filter_not _]
    exact del
  have cap := shadow lo legal hp long
  unfold fits grid at ok
  unfold B at bad
  rw [Nat.choose_two_right] at bad
  apply GradeShared.settle split card _ cap charge (ok.trans (Nat.mul_le_mul_left _ (by omega)))
    (by omega) (by omega)
  omega

theorem transversal {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (lo : 400≤N) (hi : N≤696) (law : Legal (Ground N) F) (bad : B N<F.card)
    (root : ∀ S∈F, S.card≤cutoff N → c∈S) :
    ∀ T∈Avoiders F c, reach N<T.card := by
  have least (S) (hs : S∈Avoiders F c) : lastSize N≤S.card := by
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp hs
    exact (min_le_left _ _).trans (Nat.lt_of_not_ge fun sz => out (root S mem sz))
  have ok := of_decide_eq_true (List.all_eq_true.mp numerics N (List.mem_range'_1.mpr ⟨lo,by omega⟩))
  have first := improve lo hi law bad root least (by unfold lastSize cutoff; split <;> omega)
    (valid lo (by omega)).2.2.1 (min_le_right ..) ok
  by_cases eq : N=401
  · subst N
    exact improve (s:=35) (h:=332) lo hi law bad root first (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  simpa [initial,eq] using first

end JSP233.GradeWindow
