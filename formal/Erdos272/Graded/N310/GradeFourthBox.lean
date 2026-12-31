module

public import Erdos272.Graded.N310.GradeFourthHoles
public import Erdos272.Graded.N339.GradeCornerBox
import all Erdos272.Graded.N400.GradeSecant

@[expose] public section
namespace JSP233.GradeFour
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass GradeBlank
open GradeCorner (Covered trim coreRows rim windows)
open CosetWindow (line line_card)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n d r : ℕ} {F A : Finset (Finset ℤ)}
open FirstSparseCut20258
variable {m s h g z k w : ℕ} {T : Finset ℤ} {x : ℤ} {G : Finset (Finset ℤ)}

/-- The old endpoint bound on the trimmed line, with a single
allowance for the shorter gaps. -/
def box (n m r g z d : ℕ) :=
  let b := cell n r g
  let q := (n-1)/d+2
  let M := trim r d
  let a := surcharge n r g g
  4*b*(M*(q-M))+4*a+ceiling4 (q-2*M) b (hitPrice n m) m (z-a)

theorem weighted (hi : n≤317) (size : 2*r<n)
    (law : Legal (Ground n) F) (cut : Cut n F m x T) (cov : r=0 ∨ Covered n r F)
    (hg : 0<g) (cheap : 2*m≤cell n r g)
    (pos : 0<d) (fit : 2*trim r d≤(n-1)/d+2) (room : trim r d*d≤n)
    {y : ℕ} (le : y≤four F) (obs : y≤z) :
    4*cell n r g*(StepAP F d).card+4*y≤box n m r g z d := by
  let M := trim r d
  let q := (n-1)/d+2
  let b := cell n r g
  let a := surcharge n r g g
  let U := coreRows F n d M
  have lower : r≤M*d := by
    have b := Nat.mod_lt (r+d-1) pos
    have eq := Nat.mod_add_div (r+d-1) d
    unfold M trim
    rw [Nat.mul_comm]
    omega
  have side := rim law fit room
  have core : 4*b*U.card+4*(y-a)≤ceiling4 (q-2*M) b (hitPrice n m) m (z-a) := by
    rcases U.eq_empty_or_nonempty with e|ne
    · rw [e,Finset.card_empty,Nat.mul_zero,Nat.zero_add]
      apply (Nat.mul_le_mul_left 4 (Nat.sub_le_sub_right obs a)).trans
      unfold ceiling4
      exact (Nat.le_add_left ..).trans (le_max_left ..)
    obtain ⟨c,K,sub,J,big,cap,ok,meet⟩ := windows law pos lower ne
    have cost := charge hi size law cut cov pos sub ok meet hg
    have lim : K.card≤n := (Finset.card_le_card sub).trans_eq (ground_card n)
    have pay : K.card.choose 2*m≤K.card*hitPrice n m := by
      unfold hitPrice
      have left : K.card.choose 2≤K.card*(n+7) := by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (by omega))
      rw [Nat.mul_add K.card,Nat.mul_comm m,←Nat.mul_assoc]
      exact (Nat.mul_le_mul_right m left).trans (Nat.le_add_right ..)
    refine GradeBlank.ceiling_aux cheap big (Nat.sub_le_sub_right obs a) cap ?_
    unfold a b
    omega
  have le := Nat.mul_le_mul_left (4*b) side
  rw [Nat.mul_add] at le
  change 4*b*(StepAP F d).card≤4*b*(M*(q-M))+4*b*U.card at le
  change 4*b*(StepAP F d).card+4*y≤4*b*(M*(q-M))+4*a+
    ceiling4 (q-2*M) b (hitPrice n m) m (z-a)
  omega

end JSP233.GradeFour
