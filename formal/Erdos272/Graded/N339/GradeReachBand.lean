module

public import Erdos272.Graded.N365.GradeOrbitBand
public import Erdos272.Graded.N339.GradeReach17
public import Erdos272.Graded.N339.GradeReach18
public import Erdos272.Graded.N339.GradeReach19
public import Erdos272.Graded.N339.GradeReach20
public import Erdos272.Graded.N339.GradeReach21
public import Erdos272.Graded.N339.GradeReach22
public import Erdos272.Graded.N339.GradeBranch26

@[expose] public section
namespace JSP233.GradeReach
open StarCompletion GradeBelow
set_option autoImplicit false

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

/-- The remaining first cuts are at most 16, including cuts that
were too large to be sparse on their original ground set. -/
theorem reduce (lo : 290≤N) (hi : N≤364) (law : Legal (Ground N) F) (bad : B N<F.card)
    (rem : Remains N m) (sel : First N F m c T) : m≤16 := by
  by_contra! big
  by_cases top : 23≤m
  · obtain ⟨rfl,rfl⟩ := GradeRing.large lo hi law bad rem sel top
    exact GradeBranch.exclude law bad sel
  have cut := sel.sparse (by omega)
  have cases : m=17 ∨ m=18 ∨ m=19 ∨ m=20 ∨ m=21 ∨ m=22 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact GradeOrbitBand.lower (by decide) at17.early (fun _ =>
      ⟨at17.middle,at18.previous⟩) lo hi law bad cut
  · exact GradeOrbitBand.lower (by decide) at18.early (fun _ =>
      ⟨at18.middle,at19.previous⟩) lo hi law bad cut
  · exact GradeOrbitBand.lower (by decide) at19.early (fun _ =>
      ⟨at19.middle,at20.previous⟩) lo hi law bad cut
  · exact GradeOrbitBand.lower (by decide) at20.early (fun _ =>
      ⟨at20.middle,at21.previous⟩) lo hi law bad cut
  · exact GradeOrbitBand.lower (by decide) at21.early (by intro h;omega) lo hi law bad cut
  unfold Remains at rem
  exact GradeOrbitBand.lower (by decide) front22.1 (by intro h;omega) lo (by omega) law bad cut

end JSP233.GradeReach
