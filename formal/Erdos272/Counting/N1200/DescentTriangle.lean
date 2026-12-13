module

public import Erdos272.Counting.N1264.SymmetricRectangle

@[expose] public section
namespace JSP233.DescentTriangle
open LocalizedMiddle208 MiddleJoint51 CoprimeDensity52 ResourceSymmetry56 SymmetricSieve
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 22000

private def primes : List ℕ := [2,3,5,7,11]

private def test (s : ℕ) : Bool := decide
  (25*(twice s+doubles s primes) ≤ 16*s^2+25*s+25*singles s primes)

/-- Only the difference of the endpoints enters the sieve. -/
theorem translated {a b : ℕ} (ab : a≤b) (cap : b≤1263) :
    ((UpperTriangle a b).card:ℝ) ≤ (8/25)*((b:ℝ)-a)^2+((b:ℝ)-a)/2 := by
  have all : (List.range 1264).all test=true := by decide +kernel
  have h := bound ab (ps:=primes) (by decide) (by decide)
  have ok := of_decide_eq_true (show test (b-a)=true from
    List.all_eq_true.mp all _ (List.mem_range.mpr (by omega)))
  have e : 50*(UpperTriangle a b).card ≤ 16*(b-a)^2+25*(b-a) := by omega
  have r : 50*((UpperTriangle a b).card:ℝ) ≤ 16*((b-a:ℕ):ℝ)^2+25*((b-a:ℕ):ℝ) := by exact_mod_cast e
  rw [Nat.cast_sub ab] at r
  linarith only [r]

theorem flip (a b : ℕ) :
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
theorem complete {a b : ℕ} (ab : a≤b) :
    ((coprimeRectangle a b).card:ℝ)+(UpperTriangle a b).card =
      (UpperTriangle 0 a).card+(UpperTriangle 0 b).card+(if 0<a then (1:ℝ) else 0) := by
  have cut := rectangle_cut_identity (C:=a) ab
  have tri := actual_upper_split ab
  have square := actual_square_symmetry a
  have e : (coprimeRectangle a b).card+(UpperTriangle a b).card =
      (UpperTriangle 0 a).card+(UpperTriangle 0 b).card+(if 0<a then 1 else 0) := by omega
  split_ifs at e ⊢ <;> exact_mod_cast e

/-- Once the lower cutoff exceeds the anchor, completing the rectangle
gives a quadratic saving in the cutoff, even for a longer row. -/
theorem longer {C a e : ℕ} (le : a≤e) (he : e≤1263) (ca : C≤a) :
    (C:ℝ)*e-(coprimeRectangle C e).card-(UpperTriangle 0 e).card-C*(a:ℝ) ≤
      (4316/10000)*(C:ℝ)^2+(27/100)*C-(UpperTriangle 0 C).card-
      ((16/25)*C*(a:ℝ)+(287/1000)*(a:ℝ)^2-a/2-2) := by
  have ce := ca.trans le
  have box := complete ce
  have cut := translated ce he
  have d := diagonal (he.trans (by decide))
  have u : 0≤(e:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast le)
  have v : 0≤(a:ℝ)-C := sub_nonneg.mpr (by exact_mod_cast ca)
  have x : 0≤(if 0<C then (1:ℝ) else 0) := by split <;> norm_num
  have y : (if 0<e then (1:ℝ) else 0)≤1 := by split <;> norm_num
  linarith only [d,box,cut,x,y,mul_nonneg u v,mul_nonneg u (Nat.cast_nonneg (α:=ℝ) a),
    sq_nonneg ((e:ℝ)-a-1),sq_nonneg ((e:ℝ)-a),sq_nonneg (a:ℝ),sq_nonneg (C:ℝ),
    Nat.cast_nonneg (α:=ℝ) C,u]

def gain (C a : ℕ) : ℝ :=
  (16/25)*C*(a:ℝ)+(287/1000)*(a:ℝ)^2-a/2-2

theorem row {C a e : ℕ} (le : a≤e) (he : e≤1263) (hc : C≤790) :
    (C:ℝ)*e-(coprimeRectangle C e).card-(UpperTriangle 0 e).card-C*(a:ℝ) ≤
      (4316/10000)*(C:ℝ)^2+(27/100)*C-(UpperTriangle 0 C).card-gain C a := by
  rcases le_total C a with ca|ac
  · exact longer le he ca
  have p := mul_nonneg (sub_nonneg.mpr (show (a:ℝ)≤C by exact_mod_cast ac)) (Nat.cast_nonneg (α:=ℝ) a)
  unfold gain
  linarith only [SymmetricSieve.row hc (he.trans (by decide)),p,sq_nonneg (a:ℝ),Nat.cast_nonneg (α:=ℝ) a]

#print axioms row
end
end JSP233.DescentTriangle
