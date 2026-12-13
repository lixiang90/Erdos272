module

public import Erdos272.Counting.N1264.SymmetricSieve
public import Erdos272.Arithmetic.N1264.SymmetricDiagonal

@[expose] public section
namespace JSP233.SymmetricSieve
open LocalizedMiddle208 MiddleJoint51 CoprimeDensity52 ResourceSymmetry56
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000

private def ps : List ℕ := [2,3,5,7,11]

private def test (s : ℕ) : Bool := decide (
  (21574*s-27000)^2 + 15788*50000*(twice s+doubles s ps) ≤
  15788*(60787*s^2+50000*singles s ps))

private theorem costs (s : ℕ) (hi : s≤790) : test s=true := by
  have all : (List.range 791).all test=true := by decide +kernel
  exact List.all_eq_true.mp all s (List.mem_range.mpr (by omega))

/-- A single scalar test at the length of the translated interval
bounds its upper triangle for every value of the other coordinate. -/
private theorem window {a b : ℕ} (ab : a≤b) (hi : b≤790) (c : ℝ) (cp : 0≤c) :
    (100000:ℝ)*(UpperTriangle a b).card+21574*((b:ℝ)-a)*c ≤
      60787*((b:ℝ)-a)^2+3947*c^2+27000*c := by
  let s := b-a
  let t := 21574*s-27000
  have h := bound ab (ps:=ps) (by decide) (by decide)
  have price : test s=true := costs s (by dsimp [s]; omega)
  unfold test at price
  have q := of_decide_eq_true price
  change 2*(UpperTriangle a b).card+singles s ps ≤ twice s+doubles s ps at h
  have fee : t^2+15788*100000*(UpperTriangle a b).card≤15788*60787*s^2 := by
    dsimp only [t]; omega
  have paid : (t:ℝ)^2+15788*100000*((UpperTriangle a b).card:ℝ) ≤
      15788*60787*(s:ℝ)^2 := by exact_mod_cast fee
  have edge : 21574*(s:ℝ) ≤ t+27000 := by
    exact_mod_cast (show 21574*s≤t+27000 by dsimp only [t]; omega)
  have eq : (s:ℝ)=(b:ℝ)-a := Nat.cast_sub ab
  rw [←eq]
  linarith only [paid,mul_le_mul_of_nonneg_right edge cp,sq_nonneg ((t:ℝ)-7894*c)]

private theorem flip (a b : ℕ) :
    (coprimeRectangle a b).card=(coprimeRectangle b a).card := by
  refine Finset.card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨x,y,u,v,h⟩ := mem_rectangle.mp hp
    exact mem_rectangle.mpr ⟨u,v,x,y,h.symm⟩
  · intro p hp
    obtain ⟨x,y,u,v,h⟩ := mem_rectangle.mp hp
    exact mem_rectangle.mpr ⟨u,v,x,y,h.symm⟩
  · intros; rfl
  · intros; rfl

/-- Completing a rectangle to a square leaves just the triangle over
the translated interval. The diagonal at the origin is counted once. -/
private theorem complete {a b : ℕ} (ab : a≤b) :
    ((coprimeRectangle a b).card:ℝ)+(UpperTriangle a b).card =
      (UpperTriangle 0 a).card+(UpperTriangle 0 b).card+(if 0<a then (1:ℝ) else 0) := by
  have cut := rectangle_cut_identity (C:=a) ab
  have tri := actual_upper_split ab
  have square := actual_square_symmetry a
  have e : (coprimeRectangle a b).card+(UpperTriangle a b).card =
      (UpperTriangle 0 a).card+(UpperTriangle 0 b).card+(if 0<a then 1 else 0) := by omega
  split_ifs at e ⊢ <;> exact_mod_cast e

private theorem crude {a b : ℕ} (ab : a≤b) :
    2*((UpperTriangle a b).card:ℝ) ≤ ((b:ℝ)-a)^2 := by
  have h := (twice_upper_triangle_card_le a b).trans (coprime_box_card_le a b a b)
  rw [←Nat.cast_sub ab, pow_two]
  exact_mod_cast h

/-- The same price holds for every cut e. Only the smaller-e side
requires a sieve. For e≥C the elementary area bound suffices. -/
theorem row {C e : ℕ} (hc : C≤790) (he : e≤1310) :
    (C:ℝ)*e-(coprimeRectangle C e).card-(UpperTriangle 0 e).card ≤
      (4316/10000)*(C:ℝ)^2+(27/100)*C-(UpperTriangle 0 C).card := by
  have d := diagonal he
  rcases le_total e C with low|high
  · have eq := complete low
    rw [flip e C] at eq
    have fee := window low hc C (Nat.cast_nonneg _)
    linarith only [eq,fee,d]
  by_cases pos : 0<C
  · have eq := complete high
    rw [ite_eq_left pos] at eq
    rw [ite_eq_left (pos.trans_le high)] at d
    have ne : 0≤(e:ℝ)-C := sub_nonneg.mpr (by exact_mod_cast high)
    have cp := Nat.cast_nonneg (α:=ℝ) C
    linarith only [eq,crude high,d,cp,mul_nonneg cp ne,sq_nonneg ((e:ℝ)-C),sq_nonneg (C:ℝ)]
  simp only [show C=0 by omega,Nat.cast_zero,zero_mul,mul_zero,zero_pow (by decide : 2≠0)]
  have h : UpperTriangle 0 0=∅ := by ext p; simp only [mem_triangle,Finset.notMem_empty,iff_false]; omega
  rw [h,Finset.card_empty,Nat.cast_zero]
  linarith only [Nat.cast_nonneg (α:=ℝ) (coprimeRectangle 0 e).card,
    Nat.cast_nonneg (α:=ℝ) (UpperTriangle 0 e).card]

#print axioms row
end
end JSP233.SymmetricSieve
