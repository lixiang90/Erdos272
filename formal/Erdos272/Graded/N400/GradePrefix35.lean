module

public import Erdos272.Graded.N400.GradeSmall
public import Erdos272.Graded.N400.GradeJointPrefix

@[expose] public section
namespace JSP233.GradeFresh
open StarCompletion StarResources30 JointResources31 PrivatePairExistence IntrinsicTriples208
open ProgressionPartition20258 APClasses88404 SparseSmall39
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000

variable {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}

/-- A point common to the pairs has at most N-1 partners. Otherwise
each point misses a pair and so has degree at most two. -/
private theorem pairs (lo : 16≤N) (hi : N≤61) (law : Legal (Ground N) F)
    (bad : B N<F.card) : ((F.filter IsAP).filter fun S => S.card=2).card≤N-1 := by
  let D := (F.filter IsAP).filter fun S => S.card=2
  have sub : D⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  change D.card≤N-1
  by_contra! many
  have degree (x : ℤ) (hx : x∈Ground N) : (RootPart D x).card≤2 := by
    have inc : RootPart D x⊆APSmall (RootPart F x) := by
      intro S hs
      obtain ⟨d,m⟩ := Finset.mem_filter.mp hs
      obtain ⟨a,r⟩ := Finset.mem_filter.mp d
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sub d,m⟩,(Finset.mem_filter.mp a).2,r.le⟩
    have cap := (Finset.card_le_card inc).trans (root_small_card_le_kernel x (Ground N) F law)
    have pay (T) (mem : T∈F) (out : x∉T) : (RootPart D x).card≤T.card :=
      cap.trans (Finset.card_le_card (show CommonKernel (Ground N) F x⊆T from
        fun _ h => (Finset.mem_filter.mp h).2 T (Finset.mem_filter.mpr ⟨mem,out⟩)))
    by_cases all : ∀ S∈D, x∈S
    · have eq : RootPart D x=D := Finset.filter_true_of_mem all
      have a := GradeSmall.many lo (by omega) hx law bad
      obtain ⟨T,h⟩ := Finset.card_pos.mp
        (show 0<((Avoiders F x).filter fun S => 3*S.card<2*N+2).card by omega)
      obtain ⟨mem,out⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
      have capT := pay T mem out
      rw [eq] at capT
      have := (Finset.mem_filter.mp h).2
      omega
    push Not at all
    obtain ⟨T,d,out⟩ := all
    exact (pay T (sub d) out).trans (Finset.mem_filter.mp d).2.le
  obtain ⟨T,d⟩ := Finset.card_pos.mp (show 0<D.card by omega)
  obtain ⟨x,y,_,eq⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp d).2
  have inside := law.1 T (sub d)
  have cover : D⊆RootPart D x ∪ RootPart D y := by
    intro S hs
    have hit : (S∩T).Nonempty := by
      by_cases ne : S=T
      · rw [ne,Finset.inter_self]; exact ⟨x,by simp [eq]⟩
      exact isAP_nonempty (law.2 S (sub hs) T (sub d) ne)
    obtain ⟨z,hz⟩ := hit
    simp only [eq,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton] at hz
    simp only [RootPart,Finset.mem_union,Finset.mem_filter]
    rcases hz with ⟨m,rfl|rfl⟩ <;> simp [m,hs]
  have := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have := degree x (inside (by simp [eq]))
  have := degree y (inside (by simp [eq]))
  omega

def quota (n : ℕ) := if n<62 then (n-11)^2/32 else n*(n-37)/12
def price (n : ℕ) := if n<62 then 348 else 83*n/100

private theorem small_budget (lo : 16≤N) (hi : N≤61) (law : Legal (Ground N) F)
    (bad : B N<F.card) : price N*quota N+used F<price N*(CrookedMembers F).card := by
  let D := (F.filter IsAP).filter fun S => S.card=2
  let G := F \ D
  have sub : G⊆F := Finset.sdiff_subset
  have ap := actual_AP_partition (F:=G) (k:=2) (by omega : 1≤N)
    ⟨fun S hs => law.1 S (sub hs),fun S hs T ht => law.2 S (sub hs) T (sub ht)⟩
    ∅ (by simp) (fun d _ S hs => by
      have g := subset G d hs
      have ge := card_two hs
      by_contra! small
      exact (Finset.mem_sdiff.mp g).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨sub g,is_ap hs⟩,by omega⟩))
  rw [Finset.sum_empty,Nat.add_zero] at ap
  have cover : F.filter IsAP⊆D∪G.filter IsAP := by
    intro S hs
    by_cases d : S∈D
    · exact Finset.mem_union_left _ d
    obtain ⟨mem,a⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem,d⟩,a⟩)
  have := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have pair : D.card≤N-1 := pairs lo hi law bad
  have part : (F.filter IsAP).card+(CrookedMembers F).card=F.card :=
    Finset.card_filter_add_card_filter_not _
  have cap := actual_capacity law
  rw [ground_card] at cap
  have check : (List.range' 16 46).all (fun n => decide
      (348*(quota n+n+offTail (n-1) 2 ∅)+n.choose 3≤348*B n))=true := by decide +kernel
  have ok := of_decide_eq_true (List.all_eq_true.mp check N (List.mem_range'_1.mpr ⟨lo,by omega⟩))
  rw [show price N=348 by unfold price; split <;> omega]
  unfold used
  omega

private def panel (a : ℕ) := (List.range' a 50).all fun n =>
  decide (CenterFill.fits n n 1 (price n) 0 (price n*quota n))

/-- All lengths and roots use one shadow comparison per ground size. -/
private theorem large_budget (lo : 62≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) : price N*quota N+used F<price N*(CrookedMembers F).card := by
  have block {a : ℕ} (u : a≤N) (v : N<a+50) (ok : panel a=true) :
      CenterFill.fits N N 1 (price N) 0 (price N*quota N) :=
    of_decide_eq_true (List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨u,v⟩))
  have fit : CenterFill.fits N N 1 (price N) 0 (price N*quota N) := by
    by_cases a : N<112
    · exact block (a:=62) lo a (by decide +kernel)
    by_cases b : N<162
    · exact block (a:=112) (by omega) b (by decide +kernel)
    by_cases d : N<212
    · exact block (a:=162) (by omega) d (by decide +kernel)
    by_cases e : N<262
    · exact block (a:=212) (by omega) e (by decide +kernel)
    by_cases f : N<312
    · exact block (a:=262) (by omega) f (by decide +kernel)
    by_cases g : N<362
    · exact block (a:=312) (by omega) g (by decide +kernel)
    exact block (a:=350) (by omega) (by omega) (by decide +kernel)
  have hp : (N+1)/2≤price N := by unfold price; split <;> omega
  have sh := GradeBlank.shadow (k:=1) (p:=0) (h:=price N) (by omega : 1≤N) le_rfl law lo law
    (by omega) (fun _ two => two)
  have near := Nat.mul_lt_mul_of_pos_left bad (by omega : 0<6000000*price N)
  unfold CenterFill.fits at fit
  rw [B,Nat.choose_two_right] at near
  simp only [Nat.mul_add,←Nat.mul_assoc,Nat.mul_one,Nat.zero_mul] at sh near fit
  rw [Nat.mul_assoc 6000000 (price N) (CrookedMembers F).card] at sh
  rw [Nat.mul_assoc 6000000 (price N) (quota N)] at fit
  unfold used
  omega

/-- The same weighted prefix is required at every root. The charge
includes all triples outside the long crooked avoiding subfamily. -/
theorem weightedPrefix {v : ℕ} (lo : 16≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (c : ℤ)
    (four : 4≤v) (top : v≤549) (pay : price N≤UniformNumeric84364.value v) :
    price N*quota N+used (outside F c v) <
      price N*((RootPart (CrookedMembers F) c).card+(early F c v).card) := by
  let D := crooked F c \ early F c v
  have bound : price N*quota N+used F<price N*(CrookedMembers F).card := by
    by_cases h : N<62
    · exact small_budget lo (by omega) law bad
    exact large_budget (by omega) hi law bad
  have eq : Avoiders (CrookedMembers F) c=crooked F c := by
    ext S; simp only [crooked,Avoiders,CrookedMembers,Finset.mem_filter]; tauto
  have part := root_avoider_card_partition (CrookedMembers F) c
  rw [eq] at part
  have sub : early F c v⊆crooked F c := Finset.filter_subset _ _
  have inc : D⊆F := Finset.sdiff_subset.trans
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have cost : price N*D.card≤used D := by
    rw [Nat.mul_comm,←smul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro S hs
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hs
    have big : v≤S.card := le_of_not_gt (fun l => out (Finset.mem_filter.mpr ⟨mem,l⟩))
    exact UniformCardPool20258.pool_floor (by omega : N≤2^18) (law.1 S (inc hs))
      (Finset.mem_filter.mp mem).2 four top big pay
  have count : (CrookedMembers F).card=(RootPart (CrookedMembers F) c).card+
      (early F c v).card+D.card := by
    have : D.card+(early F c v).card=(crooked F c).card :=
      Finset.card_sdiff_add_card_eq_card sub
    omega
  have total : used (outside F c v)+used D=used F := Finset.sum_sdiff inc
  rw [count,Nat.mul_add] at bound
  omega

theorem prefix35 (lo : 16≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (c : ℤ) :
    price N*quota N+used (outside F c 35) <
      price N*((RootPart (CrookedMembers F) c).card+(early F c 35).card) :=
  weightedPrefix lo hi law bad c (by decide) (by decide)
    ((show price N≤348 by unfold price; split <;> omega).trans (by decide +kernel))

/-- Taking a point outside the ground eliminates the rooted term.
This yields a lower bound on the entire short crooked prefix. -/
theorem total35 (lo : 16≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) :
    quota N < ((CrookedMembers F).filter fun S => S.card<35).card := by
  have bound := prefix35 lo hi law bad 0
  have empty : RootPart (CrookedMembers F) 0=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro S hs
    obtain ⟨m,c⟩ := Finset.mem_filter.mp hs
    have := (mem_ground N _).mp (law.1 S (Finset.mem_filter.mp m).1 c)
    omega
  have inc : early F 0 35⊆(CrookedMembers F).filter fun S => S.card<35 := by
    intro S hs
    obtain ⟨m,sm⟩ := Finset.mem_filter.mp hs
    obtain ⟨av,na⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp av).1,na⟩,sm⟩
  rw [empty,Finset.card_empty,Nat.zero_add] at bound
  by_contra! no
  have := Nat.mul_le_mul_left (price N) ((Finset.card_le_card inc).trans no)
  omega

/-- A transversal of size t leaves a precise weighted debt in the
avoiding prefix. It may itself be an arithmetic progression. -/
theorem omit35 (lo : 16≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) {T : Finset ℤ} (ht : T∈Avoiders F c) :
    price N*quota N+used (outside F c 35) <
      price N*(DegreeBudget N T.card+(early F c 35).card) := by
  obtain ⟨mem,out⟩ := Finset.mem_filter.mp ht
  exact (prefix35 lo hi law bad c).trans_le (Nat.mul_le_mul_left _
    (Nat.add_le_add (MixedOmitter20258.actual_degree law mem out) le_rfl))

end
end JSP233.GradeFresh
