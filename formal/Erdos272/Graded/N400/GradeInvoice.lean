module

public import Erdos272.Graded.N400.GradeSecant

@[expose] public section
namespace JSP233.GradeBlank
open StarCompletion APClasses88404 GradeMass FirstSparseCut20258 Density41
open CenterFill ProgressionLengths20258
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable {n m k h s w z d : ℕ} {F G : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

/-- Missing intervals at an upper bound z for the mass. Work in
units of 4b until the last division, including on prime strides. -/
def missing (n k m h z d : ℕ) :=
  let r := (n-1)/d
  let b := allowance n
  rate n h d*(4*b*tail r k+4*z-ceiling4 (r+2) b (hitFee n m) m z)

def reserve (n k m h z : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => reserve n k m h z j+missing n k m h z (j+2)

/-- Lowering the actual mass by one can forfeit at most one unit
of the scaled hole allowance, per stride. -/
private theorem difference (hi : n≤720) (law : Legal (Ground n) F)
    (cut : Cut n F m c T) (sub : G⊆F) (pos : 0<d) (obs : mass F≤z) (k h : ℕ) :
    missing n k m h z d≤4*allowance n*saved G n k h d+4*h*(z-mass F) := by
  let b := allowance n
  let q := (n-1)/d+2
  let t := tail ((n-1)/d) k
  let A := (StepAP F d).card
  let g := t-(StepAP G d).card
  have inc : (StepAP G d).card≤A := Finset.card_le_card (Finset.filter_subset_filter _ sub)
  have grid : t≤A+g := by unfold g; omega
  have cost : 4*b*A+4*mass F≤ceiling4 q b (hitFee n m) m z := weighted hi law cut pos obs
  have pay : 4*b*t+4*z-ceiling4 q b (hitFee n m) m z≤4*b*g+4*(z-mass F) := by
    have price := Nat.mul_le_mul_left (4*b) grid
    rw [Nat.mul_add] at price
    omega
  have cheap : rate n h d≤h := by unfold rate; split_ifs <;> first | exact Nat.sub_le .. | exact Nat.zero_le _ | exact le_rfl
  change rate n h d*(4*b*t+4*z-ceiling4 q b (hitFee n m) m z)≤
    4*b*(rate n h d*g)+4*h*(z-mass F)
  linarith only [Nat.mul_le_mul_left (rate n h d) pay,Nat.mul_le_mul_right (z-mass F) cheap]

theorem exact_rebate (hi : n≤720) (law : Legal (Ground n) F)
    (cut : Cut n F m c T) (sub : G⊆F) (obs : mass F≤z) (len : s+2≤n)
    (paid : s*h≤allowance n*w) (k : ℕ) :
    reserve n k m h z s/(4*allowance n)≤
      (∑ d∈Finset.Icc 1 (n-1),saved G n k h d)+w*(z-mass F) := by
  have all (i : ℕ) : reserve n k m h z i≤
      4*allowance n*(∑ d∈Finset.Icc 2 (i+1),saved G n k h d)+4*(i*h)*(z-mass F) := by
    induction i with
    | zero => simp [reserve]
    | succ i ih =>
      have next := difference hi law cut sub (by omega : 0 < i+2) obs k h
      rw [reserve,Finset.sum_Icc_succ_top (by omega : 2≤ i+1+1)]
      linarith only [ih,next]
  have bigger := Finset.sum_le_sum_of_subset
    (Finset.Icc_subset_Icc (by decide : 1≤2) (by omega : s+1≤n-1)) (f:=saved G n k h)
  have pb : 0<4*allowance n := by unfold allowance; split <;> omega
  apply Nat.le_of_mul_le_mul_left _ pb
  linarith only [all s, Nat.mul_le_mul_left (4*allowance n) bigger,
    Nat.mul_le_mul_right (z-mass F) paid, Nat.div_mul_le_self (reserve n k m h z s) (4*allowance n)]

/-- The payment left over after using the actual vacant intervals. -/
noncomputable def owed (F : Finset (Finset ℤ)) (n t h w : ℕ) :=
  w*mass F-∑ d∈Finset.Icc 1 (n-1),saved (F.filter fun S => ¬S.card<t) n (t-1) h d

/-- Use the sharper estimate on the small grounds. Keeping the linear
option makes the existing certificates valid without extra assumptions. -/
def net (n k m h s w z : ℕ) :=
  let old := (w-credit n k m h s)*z+expense n k m h s
  if n<394 ∧ s*h≤allowance n*w then min old (w*z-reserve n k m h z s/(4*allowance n)) else old

theorem due {t : ℕ} (hi : n≤720) (law : Legal (Ground n) F) (cut : Cut n F m c T)
    (low : 7≤m) (len : s+2≤n) (obs : mass F≤z) :
    owed F n t h w≤net n (t-1) m h s w z := by
  let G := F.filter fun S => ¬S.card<t
  have sub : G⊆F := Finset.filter_subset _ _
  have old : owed F n t h w≤(w-credit n (t-1) m h s)*z+expense n (t-1) m h s := by
    have cutback := rebate hi law cut low sub (t-1) h s len
    have small := Nat.mul_le_mul_left (w-credit n (t-1) m h s) obs
    have adj := Nat.mul_le_mul_right (mass F)
      (show w≤w-credit n (t-1) m h s+credit n (t-1) m h s by omega)
    rw [Nat.add_mul] at adj
    unfold owed
    dsimp only [G] at cutback
    omega
  unfold net
  dsimp only
  split
  · rename_i limits
    refine le_min old ?_
    have grant := exact_rebate hi law cut sub obs len limits.2 (t-1)
    unfold owed
    dsimp only [G] at grant
    rw [Nat.mul_sub] at grant
    have := Nat.mul_le_mul_left w obs
    omega
  exact old

end JSP233.GradeBlank
