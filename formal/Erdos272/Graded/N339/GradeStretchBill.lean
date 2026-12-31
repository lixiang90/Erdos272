module

public import Erdos272.Graded.N339.GradeStretchPrice

@[expose] public section
namespace JSP233.GradeRing
open StarCompletion PrivatePairExistence SparseSmall39 IntrinsicTriples208
open GradeBelow (omitted trim First)
open CenterFill (grid)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000

variable {n l h u b d r E w m : ℕ} {F : Finset (Finset ℤ)} {T : Finset ℤ} {c x : ℤ}

def chargeCost (n l E h u b d w : ℕ) :=
  (h-1)*DegreeBudget n b+h*(w*(∑ i∈Finset.range (d+1),i.choose 2))+discount n l E u

def enough (n l E h u b d w r : ℕ) := decide ((n+1)/2≤h ∧ h≤u ∧
  grid n d h 0+6000000*chargeCost n l E h u b d w ≤
    6000000*(h*(n*(n-1)/2+1+(n-1)/4)+(u-h)*r))

/-- A constant allowance on the omitted triple pool can be used
with any certified local price. -/
theorem poolCharge {z : ℕ} (lo : 290≤n) (hi : n≤399) (law : Legal (Ground n) F)
    (bad : B n<F.card) (small : ∀ S∈F,S.card≤d → x∈S)
    {Q : Finset ℤ} (mq : Q∈F) (miss : x∉Q) (cost : Q.card≤w)
    (mem : T∈F) (out : c∉T) (bound : T.card≤b)
    (large : u*(omitted F c).card≤(∑ S∈omitted F c,(Pool S).card)+z)
    (height : (n+1)/2≤h) (le : h≤u)
    (test : grid n d h 0+6000000*((h-1)*DegreeBudget n b+
      h*(w*(∑ i∈Finset.range (d+1),i.choose 2))+z) ≤
        6000000*(h*(n*(n-1)/2+1+(n-1)/4)+(u-h)*r)) :
    (omitted F c).card<r := by
  by_contra! many
  let A := CrookedMembers F
  let R := RootPart A c
  let D := omitted F c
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
  change u*D.card≤(∑ S∈D,(Pool S).card)+z at large
  have bill := trim (by omega : 62≤n) law (show 0+(n+1)/2≤h by omega) small mq miss
  rw [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at bill
  have charged := Nat.mul_le_mul_left (h-1)
    ((MixedOmitter20258.actual_degree law mem out).trans (degreeBudget_mono n bound))
  have short := Nat.mul_le_mul_left h
    (Nat.mul_le_mul_right (∑ i∈Finset.range (d+1),i.choose 2) cost)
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
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at test bill charged short force
  omega

/-- Short progressions and short crooked sets may use different roots
and different upper bounds on the length of their transversals. -/
theorem shortfall (lo : 290≤n) (hi : n≤399) (law : Legal (Ground n) F)
    (bad : B n<F.card) (small : ∀ S∈F,S.card≤d → x∈S)
    {Q : Finset ℤ} (mq : Q∈F) (miss : x∉Q) (cost : Q.card≤w)
    (mem : T∈F) (out : c∉T) (bound : T.card≤b)
    (ll : 18≤l) (lh : l≤36) (least : ∀ S∈omitted F c,l≤S.card)
    (localFee : rate l E u) (check : enough n l E h u b d w r=true) : (omitted F c).card<r := by
  obtain ⟨height,le,test⟩ := of_decide_eq_true check
  let A := CrookedMembers F
  let D := omitted F c
  have sub : D⊆A := Finset.filter_subset _ _
  have inc : D⊆F := sub.trans (Finset.filter_subset _ _)
  have large := gross ll lh hi (A:=D)
    ⟨fun S hs => law.1 S (inc hs),fun S hs T ht => law.2 S (inc hs) T (inc ht)⟩
    (fun S hs => (Finset.mem_filter.mp (sub hs)).2) least localFee
  exact poolCharge lo hi law bad small mq miss cost mem out bound large height le test

theorem high (lo : 290≤n) (hi : n≤399) (law : Legal (Ground n) F)
    (bad : B n<F.card) (cut : First n F m c T)
    (ll : 18≤m) (lh : m≤36) (localFee : rate m E h)
    (check : enough n m E h h m 4 m 0=true) : False := by
  obtain ⟨x,hx,small⟩ := GradeFresh.common (by omega) hi law bad
  obtain ⟨Q,hq,out,sm⟩ := cut.all_miss x hx
  have initial : 4≤GradeFresh.initial n := by unfold GradeFresh.initial;split_ifs <;> omega
  have := shortfall lo hi law bad (fun S hs t => small S hs (t.trans initial))
    (Finset.mem_filter.mp hq).1 out sm (Finset.mem_filter.mp cut.omitter).1 cut.misses
    cut.size.le ll lh (fun S hs => cut.earlier S (Finset.mem_filter.mp hs).1
      (Finset.mem_filter.mp hs).2) localFee check
  omega

end JSP233.GradeRing
