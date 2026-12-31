module

public import Erdos272.Graded.N339.GradeArcs10
public import Erdos272.Graded.N339.GradeArcs11
public import Erdos272.Graded.N339.GradeArcs12
public import Erdos272.Graded.N339.GradeArcs13
public import Erdos272.Graded.N339.GradeArcs15
public import Erdos272.Graded.N339.GradeReach16
public import Erdos272.Graded.N339.GradeReachBand
public import Erdos272.Graded.N339.GradeRingRun
public import Erdos272.Graded.N365.GradeBelowRun

@[expose] public section
namespace JSP233.GradeArcs
open StarCompletion GradeBelow FirstSparseCut20258
open GradeOrbitBand (lower)
set_option autoImplicit false

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem sixteen (lo : 290≤N) (hi : N≤364) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 16 c T) : False :=
  lower (by decide) GradeReach.at16.early (fun _ =>
    ⟨GradeReach.at16.middle,GradeReach.at17.previous⟩) lo hi law bad cut

theorem central (lo : 354≤N) (hi : N≤364) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (low : 9≤m) (high : m≤15) : False := by
  have cases : m=9 ∨ m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lower (by decide) front9.1 (fun _ => ⟨front9.2,at10.previous⟩) lo hi law bad cut
  · exact lower (by decide) at10.early (fun _ => ⟨at10.middle,at11.previous⟩) lo hi law bad cut
  · exact lower (by decide) at11.early (fun _ => ⟨at11.middle,late11⟩) lo hi law bad cut
  · exact exclude (by decide) (GradeTier.split small12 early12) middle12 at13.previous lo hi law bad cut
  · exact lower (by decide) (GradeTier.split small13 at13.early) (fun _ =>
      ⟨at13.middle,at14.previous⟩) lo hi law bad cut
  · exact lower (by decide) at14.early (fun _ => ⟨at14.middle,at15.previous⟩) lo hi law bad cut
  · exact lower (by decide) at15.early (fun _ =>
      ⟨at15.middle,GradeReach.at16.previous.onBand (by decide) le_rfl⟩) lo hi law bad cut

theorem reduce (lo : 290≤N) (hi : N≤364) (law : Legal (Ground N) F) (bad : B N<F.card)
    (rem : Remains N m) (sel : First N F m c T) : N≤353 ∧ m≤15 := by
  have top := GradeReach.reduce lo hi law bad rem sel
  have cut := sel.sparse (by omega)
  have small : m≤15 := by
    by_contra! big
    obtain rfl : m=16 := by omega
    exact sixteen lo hi law bad cut
  refine ⟨?_,small⟩
  by_contra! big
  refine central big hi law bad cut ?_ small
  have lowerBound := rem.1
  unfold bottom at lowerBound
  split at lowerBound <;> omega

theorem upper (lo : 354≤N) (hi : N≤364) (law : Legal (Ground N) F) : F.card≤B N := by
  by_contra! bad
  rcases window (by omega) (by omega) law bad with ⟨d,hd,root,_⟩|⟨k,d,U,rem,sel⟩
  · exact GradeRing.common (by omega) hi hd law bad root
  have := (reduce (by omega) hi law bad rem sel).1
  omega

end JSP233.GradeArcs
