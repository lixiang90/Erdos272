module

public import Erdos272.Graded.N318.GradeDeltaOuter
public import Erdos272.Graded.N318.GradeDeltaNine
public import Erdos272.Graded.N318.GradeDeltaTen
public import Erdos272.Graded.N318.GradeDeltaLate
public import Erdos272.Graded.N339.GradeCentreBand

@[expose] public section
namespace JSP233.GradeDeltaRun
open StarCompletion GradeBelow FirstSparseCut20258
open GradeOrbitBand (lower)
set_option autoImplicit false

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem fifteen (lo : 310≤N) (hi : N≤338) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 15 c T) : False :=
  lower (by decide) at15.early (fun _ =>
    ⟨at15.middle,GradeReach.at16.previous.onBand (by decide) (by decide)⟩) lo hi law bad cut

theorem short (lo : 318≤N) (hi : N≤338) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (step : m=9 ∨ m=10) : False := by
  rcases step with rfl|rfl
  · exact lower (by decide) front9.1 (fun _ => ⟨front9.2,at10.previous⟩) lo hi law bad cut
  exact lower (by decide) at10.early (fun _ => ⟨at10.middle,late11⟩) lo hi law bad cut

def left (n m : ℕ) :=
  if n<310 then 8≤m ∧ m≤15 else if n<318 then 8≤m ∧ m≤14 else 11≤m ∧ m≤14

theorem reduce (lo : 290≤N) (hi : N≤338) (law : Legal (Ground N) F)
    (bad : B N<F.card) (rem : Remains N m) (sel : First N F m c T) : left N m := by
  have top := (GradeGapsBand.reduce lo (by omega) law bad rem sel).2
  unfold GradeGapsBand.left at top
  have cut := sel.sparse (by split_ifs at top <;> omega)
  unfold left
  split
  · split_ifs at top <;> omega
  have sm : m≤14 := by
    by_contra! large
    obtain rfl : m=15 := by split_ifs at top <;> omega
    exact fifteen (by omega) hi law bad cut
  split
  · split_ifs at top
    omega
  refine ⟨?_,sm⟩
  by_contra! small
  exact short (by omega) hi law bad cut (by split_ifs at top <;> omega)

end JSP233.GradeDeltaRun
