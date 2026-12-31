module

public import Erdos272.Graded.N365.GradeBelowDual
public import Erdos272.Graded.N365.GradeBelowSix

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence SparseSmall39 IntrinsicTriples208
open GradeWindow GradeMass GradeFresh FirstSparseCut20258 APClasses88404
open CenterFill (fits grid)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 32000

variable {N m l w h u s : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

def refund (n l w h : ℕ) :=
  min (h-(n+1)/2) (GradeTwice.charge n (l-2) 1 0 w/100)

def expense (n m l w u : ℕ) := w*u+(GradeTwice.budget n (l-2) m w+99)/100

def enough (n m l w h d u v : ℕ) : Prop :=
  (n+1)/2≤h ∧ fits n n d h (refund n l w h) (expense n m l w u+h*v)

instance (n m l w h d u v : ℕ) : Decidable (enough n m l w h d u v) := by
  unfold enough
  infer_instance

/-- Two units of defect or the one-mark allowance pay for 2w. Leave
the private triple pool intact for the remaining part of h. -/
private theorem account (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (least : ∀ S∈F,2≤S.card) (big : 7≤l) (cap : mass F+(before F l).card≤u) (w h : ℕ) :
    2*w*(CrookedMembers F).card+refund N l w h*(StepAP F 1).card≤expense N m l w u := by
  have signed := debit law cut least big w
  have save := Nat.mul_le_mul_right (StepAP F 1).card
    (show 100*refund N l w h≤GradeTwice.charge N (l-2) 1 0 w by unfold refund; omega)
  rw [Nat.mul_assoc] at save
  have top := Nat.mul_le_mul_left w cap
  unfold expense
  omega

theorem recent (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : Cut N F m c T) (least : ∀ S∈F,s≤S.card) (low : 4≤s) (top : s≤549) (big : 7≤l)
    (ok : enough N m l w (2*w+UniformNumeric84364.value s) (s-1) u 0) :
    u<mass F+(before F l).card := by
  by_contra! cap
  obtain ⟨rate,fit⟩ := ok
  apply bad.not_ge
  refine CenterFill.upper le_rfl le_rfl (by omega) law fit
    (fun {S} hs _ => by have := least S hs; omega) (by unfold refund; omega) ?_
  intro A sub
  have pay := account law cut (fun S hs => (show 2≤s by omega).trans (least S hs))
    big cap w (2*w+UniformNumeric84364.value s)
  have lim := Nat.mul_le_mul_left (2*w) (Finset.card_le_card sub)
  have pools := floor_sum hi law sub least low top le_rfl
  unfold GradeFresh.used at pools
  rw [Nat.add_mul,Nat.mul_zero,Nat.add_zero]
  omega

theorem initial_price (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T)
    (least : ∀ S∈F,2≤S.card) (big : 7≤m)
    (ok : enough N m m w (2*w+1) 5 u (20*m)) : u<mass F+(before F m).card := by
  by_contra! cap
  obtain ⟨rate,fit⟩ := ok
  obtain ⟨x,hx,root⟩ := GradeFresh.common (by omega) hi law bad
  obtain ⟨Q,hq,out,sm⟩ := cut.crooked x hx
  have hp : refund N m w (2*w+1)+(N+1)/2≤2*w+1 := by unfold refund; omega
  have bill := trim (d:=5) (by omega) law hp (fun S hs len => root S hs (by
    unfold initial; split_ifs <;> omega)) (Finset.mem_filter.mp hq).1 out
  have each (S) (hs : S∈CrookedMembers F) : 1≤(Pool S).card := by
    obtain ⟨mem,cr⟩ := Finset.mem_filter.mp hs
    exact GradeAvoiders.one_triple (by omega : N≤2^18) (law.1 S mem) cr
      (Finset.card_pos.mp (by have := least S mem; omega))
  have unit := Finset.sum_le_sum each
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at unit
  have sum := account law cut least big cap w (2*w+1)
  have short := Nat.mul_le_mul_left (2*w+1) (Nat.mul_le_mul_left 20 sm)
  unfold fits at fit
  rw [B,Nat.choose_two_right] at bad
  have force := Nat.mul_lt_mul_of_pos_left bad (by omega : 0<2*w+1)
  rw [show (∑ i∈Finset.range (5+1),i.choose 2)=20 by decide,Nat.mul_comm Q.card] at bill
  unfold GradeFresh.used at bill
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one,Nat.add_mul,Nat.one_mul] at bill fit force short sum
  omega

end JSP233.GradeBelow
