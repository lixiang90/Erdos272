module

public import Erdos272.Graded.N339.GradeRing

@[expose] public section
namespace JSP233.GradeRing
open StarCompletion PrivatePairExistence SparseSmall39 IntrinsicTriples208
open GradeBelow (omitted trim)
open GradeOrbit (budget)
open CenterFill (grid)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000

variable {n l h u b d r : ℕ} {F : Finset (Finset ℤ)} {T : Finset ℤ} {c : ℤ}

def lineBill (n l h u b d : ℕ) := (h-1)*DegreeBudget n b+
  h*(b*(∑ i∈Finset.range (d+1),i.choose 2))+budget n (l-1)*(u-UniformNumeric84364.value l)

def fits (n l h u b d r : ℕ) :=
  decide ((n+1)/2≤h ∧ h≤u ∧ u≤price l ∧
    grid n d h 0+6000000*lineBill n l h u b d ≤
      6000000*(h*(n*(n-1)/2+1+(n-1)/4)+(u-h)*r))

/-- Distinguish the minimum size l for crooked avoiders from an upper
bound b for one arbitrary avoider. The discount is paid only on the
crooked avoiders close to a core, at most once for each source. -/
theorem charge (lo : 290≤n) (hi : n≤399) (law : Legal (Ground n) F)
    (bad : B n<F.card) (small : ∀ S∈F,S.card≤d → c∈S)
    (mem : T∈F) (out : c∉T) (bound : T.card≤b)
    (ll : 18≤l) (lh : l≤36) (least : ∀ S∈omitted F c,l≤S.card)
    (check : fits n l h u b d r=true) : (omitted F c).card<r := by
  obtain ⟨height,le,cap,test⟩ := of_decide_eq_true check
  by_contra! many
  let A := CrookedMembers F
  let R := RootPart A c
  let D := omitted F c
  have sub : D⊆A := Finset.filter_subset _ _
  have inc : D⊆F := sub.trans (Finset.filter_subset _ _)
  have pair : R.card+D.card=A.card := Finset.card_filter_add_card_filter_not _
  have used : (∑ S∈R,(Pool S).card)+(∑ S∈D,(Pool S).card)=GradeFresh.used A :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have root : R.card≤∑ S∈R,(Pool S).card := by
    apply le_trans (b:=∑ _S∈R,1) (by simp)
    apply Finset.sum_le_sum
    intro S hs
    obtain ⟨m,cr⟩ := Finset.mem_filter.mp (show S∈A from (Finset.mem_filter.mp hs).1)
    exact GradeAvoiders.one_triple (by omega : n≤2^18) (law.1 S m) cr
      (SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad;omega) m)
  have large := total ll lh hi (A:=D)
    ⟨fun S hs => law.1 S (inc hs),fun S hs T ht => law.2 S (inc hs) T (inc ht)⟩
    (fun S hs => (Finset.mem_filter.mp (sub hs)).2) least cap
  have bill := trim (by omega : 62≤n) law (show 0+(n+1)/2≤h by omega) small mem out
  rw [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at bill
  have charged := Nat.mul_le_mul_left (h-1)
    ((MixedOmitter20258.actual_degree law mem out).trans (degreeBudget_mono n bound))
  have short := Nat.mul_le_mul_left h
    (Nat.mul_le_mul_right (∑ i∈Finset.range (d+1),i.choose 2) bound)
  have gain := Nat.mul_le_mul_left (u-h) many
  have recov : (h-1)*R.card+R.card=h*R.card := by
    rw [←Nat.succ_mul,show (h-1).succ=h by omega]
  have extra : (u-h)*D.card+h*D.card=u*D.card := by rw [←Nat.add_mul,Nat.sub_add_cancel le]
  rw [B,Nat.choose_two_right] at bad
  have force := Nat.mul_lt_mul_of_pos_left bad (by omega : 0<h)
  change (h-1)*R.card≤_ at charged
  change (u-h)*r≤(u-h)*D.card at gain
  change 6000000*(h*F.card+GradeFresh.used A) ≤
    grid n d h 0+6000000*h*(A.card+_) at bill
  rw [←pair] at bill
  unfold lineBill at test
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at test bill charged short force
  omega

end JSP233.GradeRing
