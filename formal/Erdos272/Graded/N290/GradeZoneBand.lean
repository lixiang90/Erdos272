module

public import Erdos272.Graded.N294.GradeSquareBand
public import Erdos272.Graded.N290.GradeZoneMid13
public import Erdos272.Graded.N290.GradeZoneEarly13
public import Erdos272.Graded.N290.GradeZoneEnd13
public import Erdos272.Graded.N290.GradeZoneEarly12
public import Erdos272.Graded.N290.GradeZoneEnd12
public import Erdos272.Graded.N290.GradeZoneEarly11
public import Erdos272.Graded.N290.GradeZoneEnd11
public import Erdos272.Graded.N290.GradeZoneEnd10

@[expose] public section
namespace JSP233.GradeZoneRun
open StarCompletion GradeBelow FirstSparseCut20258
open GradeTier (Early)
open GradeBridgeRun (join)
open GradeQuadRun (later)
open GradeSquareRun (restrict front10 small11 small12 left13 right13 late11 late12 late13)
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

/-- Reuse the shorter initial layers and the bounds for the next
cut. Only the two top layers and the prefix at v = 10 for cut 13
require new prices on the four smallest grounds. -/
theorem middle (lo : 290≤N) (hi : N≤293) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (low : 10≤m) (high : m≤13) : False := by
  rcases (show m=10 ∨ m=11 ∨ m=12 ∨ m=13 by omega) with rfl|rfl|rfl|rfl
  · exact GradeQuad.exclude (by decide) (restrict le_rfl (by decide) front10) end10
      (later le_rfl (by decide) late11) lo hi law bad cut
  · exact GradeQuad.exclude (by decide)
      (GradeTier.split (restrict le_rfl (by decide) small11) early11) end11
      (later le_rfl (by decide) late12) lo hi law bad cut
  · exact GradeQuad.exclude (by decide)
      (GradeTier.split (restrict le_rfl (by decide) small12) early12) end12
      (later le_rfl (by decide) late13) lo hi law bad cut
  have right : Early 290 293 13 11 11 :=
    restrict (a:=290) (b:=309) le_rfl (by decide) right13
  have low13 : Early 290 293 13 6 11 := join (restrict le_rfl (by decide) left13)
    (join mid13 right)
  exact GradeQuad.exclude (by decide) (GradeTier.split low13 early13) end13
    (later (by decide) (by decide) GradeQuadRun.late14) lo hi law bad cut

theorem upper (lo : 290≤N) (hi : N≤293) (law : Legal (Ground N) F) : F.card≤B N := by
  by_contra! bad
  rcases window lo (by omega) law bad with ⟨d,hd,root,_⟩|⟨k,d,U,rem,sel⟩
  · exact GradeChart.common lo (by omega) hd law bad root
  obtain ⟨_,low,high⟩ := GradeSquareRun.reduce lo (by omega) law bad rem sel
  exact middle lo hi law bad (sel.sparse (by omega)) low high

end JSP233.GradeZoneRun
