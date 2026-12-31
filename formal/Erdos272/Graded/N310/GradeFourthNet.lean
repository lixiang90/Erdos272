module

public import Erdos272.Graded.N310.GradeFourthBill
public import Erdos272.Graded.N339.GradeCornerNet
public import Erdos272.Graded.N318.GradeThirdDual
public import Erdos272.Graded.N339.GradeGapsBands

@[expose] public section
namespace JSP233.GradeFour
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass GradeBlank
open CosetWindow (line line_card)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n d r : ℕ} {F A : Finset (Finset ℤ)}
open FirstSparseCut20258 CenterFill ProgressionLengths20258
variable {m s h g z k w : ℕ} {T : Finset ℤ} {x : ℤ} {G : Finset (Finset ℤ)}

open GradeCorner (radius valid Covered full)
open GradeTern (three)

/-- Rounding is applied once, before all strides share the same budget. -/
def mean (u v a b : ℕ) := (u*a+v*b+(u+v)-1)/(u+v)

private theorem average {u v a b A B : ℕ} (le : a≤b) (small : a≤A) (big : b≤B) :
    u*a+v*b≤(u+v)*mean u v a b ∧ mean u v a b≤b ∧ mean u v a b≤mean u v A B := by
  unfold mean
  by_cases zero : u+v=0
  · rw [show u=0 by omega,show v=0 by omega];simp
  have pos : 0<u+v := Nat.pos_of_ne_zero zero
  refine ⟨?_,?_,Nat.div_le_div_right (by gcongr)⟩
  · have bound := Nat.lt_mul_div_succ (u*a+v*b+(u+v)-1) pos
    rw [Nat.mul_succ] at bound
    omega
  rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,Nat.mul_add b,
    Nat.mul_comm b u,Nat.mul_comm b v]
  have := Nat.mul_le_mul_left u le
  omega

noncomputable def owedPair (F : Finset (Finset ℤ)) (n t h u v : ℕ) :=
  u*three F+v*four F-∑ d∈Finset.Icc 1 (n-1),saved (F.filter fun S => ¬S.card<t) n (t-1) h d

def priceAt (n k m h s w z r g : ℕ) :=
  let b := cell n r g
  w*z-amount n k m h r g z (min s (b*w/h))/(4*b)

def bill (n k m h s u v e a b : ℕ) :=
  let z := mean u v a b
  let w := u+v
  let old := if 2*m≤n+28 then priceAt n k m h s w z 0 1 else w*z
  if valid n e ∧ 2*m≤cell n (radius n e) 8 then
    min old (priceAt n k m h s w z (radius n e) 8)
  else old

theorem due {e t a b u v : ℕ} (lo : 290≤n) (hi : n≤317) (law : Legal (Ground n) F)
    (cut : Cut n F m x T) (len : s+2≤n)
    (dens : e≠0 → GradeOmit.Dense n e (StepAP F 1).card)
    (small : three F≤a) (big : four F≤b) :
    owedPair F n t h u v≤bill n (t-1) m h s u v e a b := by
  have le : three F≤four F :=
    Finset.sum_le_sum fun S _ => min_le_min_right _ (by decide : 3≤4)
  obtain ⟨cap,down,up⟩ := average (u:=u) (v:=v) le small big
  let w := u+v
  let z := mean u v a b
  have atR {r g : ℕ} (size : 2*r<n) (cov : r=0 ∨ Covered n r F) (hg : 0<g)
      (cheap : 2*m≤cell n r g) :
      owedPair F n t h u v≤priceAt n (t-1) m h s w z r g := by
    let j := min s (cell n r g*w/h)
    let G := F.filter fun S => ¬S.card<t
    have paid : j*h≤cell n r g*w :=
      (Nat.mul_le_mul_right _ (min_le_right ..)).trans (Nat.div_mul_le_self ..)
    have sub : G⊆F := Finset.filter_subset _ _
    have short : j+2≤n := by unfold j; omega
    have grant := balance hi size law cut cov hg cheap sub down up short paid (t-1)
    unfold owedPair priceAt
    dsimp only [G,j,w,z] at grant ⊢
    rw [Nat.mul_sub] at grant
    have := Nat.mul_le_mul_left (u+v) up
    omega
  have old : owedPair F n t h u v ≤
      if 2*m≤n+28 then priceAt n (t-1) m h s w z 0 1 else w*z := by
    split
    · rename_i cheap
      exact atR (by omega) (Or.inl rfl) (by decide) (by simpa [cell] using cheap)
    exact (Nat.sub_le ..).trans (cap.trans (Nat.mul_le_mul_left _ up))
  unfold bill
  dsimp only
  split
  swap
  · exact old
  rename_i ok
  obtain ⟨⟨nz,width,high⟩,cheap⟩ := ok
  have lower := (dens nz).1
  exact le_min old (atR (by omega) (Or.inr (full law width (by omega))) (by decide) cheap)

end JSP233.GradeFour
