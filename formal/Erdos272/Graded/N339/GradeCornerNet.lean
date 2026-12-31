module

public import Erdos272.Graded.N339.GradeCornerBill
public import Erdos272.Graded.N339.GradeGapsBands

@[expose] public section
namespace JSP233.GradeCorner
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass GradeBlank
open CosetWindow (line line_card)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n d r : ℕ} {F A : Finset (Finset ℤ)}
open FirstSparseCut20258 CenterFill ProgressionLengths20258
variable {m s h g z k w : ℕ} {T : Finset ℤ} {x : ℤ} {G : Finset (Finset ℤ)}

def radius (n e : ℕ) := Nat.sqrt ((n+1)^2-4*GradeBracket.cutoff n e)/2+1

def valid (n e : ℕ) :=
  e≠0 ∧ 5*radius n e≤2*(n+1) ∧
    (n+1)^2<4*(GradeBracket.cutoff n e+1)+4*radius n e^2

instance (n e : ℕ) : Decidable (valid n e) := by unfold valid; infer_instance

def bill (n k m h s w e z : ℕ) :=
  let old := GradeBlank.net n k m h s w z
  let r := radius n e
  let g := 8
  let b := cell n r g
  let j := min s (b*w/h)
  if valid n e ∧ 2*m≤b then min old (w*z-amount n k m h r g z j/(4*b)) else old

theorem due {e t : ℕ} (lo : 290≤n) (hi : n≤399) (law : Legal (Ground n) F)
    (cut : Cut n F m x T) (low : 7≤m) (len : s+2≤n)
    (dens : e≠0 → GradeOmit.Dense n e (StepAP F 1).card)
    (obs : mass F≤z) :
    owed F n t h w≤bill n (t-1) m h s w e z := by
  have old := GradeBlank.due (by omega : n≤720) law cut low len obs (t:=t) (w:=w) (h:=h)
  unfold bill
  dsimp only
  split
  swap
  · exact old
  rename_i ok
  apply le_min old
  obtain ⟨⟨nz,width,high⟩,cheap⟩ := ok
  have lower := (dens nz).1
  have cov := full (r:=radius n e) law width (by omega)
  let j := min s (cell n (radius n e) 8*w/h)
  let G := F.filter fun S => ¬S.card<t
  have paid : j*h≤cell n (radius n e) 8*w :=
    (Nat.mul_le_mul_right _ (min_le_right ..)).trans (Nat.div_mul_le_self ..)
  have sub : G⊆F := Finset.filter_subset _ _
  have short : j+2≤n := by unfold j; omega
  have grant := balance hi (by omega : 2*radius n e<n) law cut cov (by decide : 0<8)
    cheap sub obs short paid (t-1)
  unfold owed
  dsimp only [G,j] at grant
  rw [Nat.mul_sub] at grant
  have := Nat.mul_le_mul_left w obs
  omega

end JSP233.GradeCorner
