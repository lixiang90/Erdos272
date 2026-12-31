module

public import Erdos272.Graded.N318.GradeTwinBand
public import Erdos272.Graded.N310.GradePeakEight
public import Erdos272.Graded.N310.GradeQuadFirst11
public import Erdos272.Graded.N310.GradeQuadEnd11
public import Erdos272.Graded.N310.GradeQuadEnd12
public import Erdos272.Graded.N310.GradeQuadEnd13
public import Erdos272.Graded.N310.GradeQuadLater12
public import Erdos272.Graded.N310.GradeQuadLater13
public import Erdos272.Graded.N310.GradeQuadLater11
public import Erdos272.Graded.N310.GradeQuadLater14
public import Erdos272.Graded.N310.GradeQuadLater10
public import Erdos272.Graded.N310.GradeQuadEnd9
public import Erdos272.Graded.N310.GradeQuadEnd10
public import Erdos272.Graded.N310.GradePeakFront9
public import Erdos272.Graded.N310.GradePeakFront10
public import Erdos272.Graded.N310.GradePeakEarly12
public import Erdos272.Graded.N310.GradePeakSmall12
public import Erdos272.Graded.N310.GradePeakEarly13
public import Erdos272.Graded.N310.GradePeakSmall13

@[expose] public section
namespace JSP233.GradeQuadRun
open StarCompletion GradeBelow FirstSparseCut20258
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem later {a b u v : ℕ} (left : a≤u) (right : v≤b) (h : GradeQuad.Later a b m) :
    GradeQuad.Later u v m := by
  constructor
  · intro n F c T lo hi
    exact h.penult (left.trans lo) (hi.trans right) (F:=F) (c:=c) (T:=T)
  intro n F c T lo hi
  exact h.last (left.trans lo) (hi.trans right) (F:=F) (c:=c) (T:=T)

theorem nine (lo : 290≤N) (hi : N≤317) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 9 c T) : False :=
  GradeQuad.exclude (by decide) front9 end9 late10 lo hi law bad cut

theorem middle (lo : 310≤N) (hi : N≤317) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (low : 10≤m) (high : m≤13) : False := by
  rcases (show m=10 ∨ m=11 ∨ m=12 ∨ m=13 by omega) with rfl|rfl|rfl|rfl
  · exact GradeQuad.exclude (by decide) front10 end10 late11 lo hi law bad cut
  · exact GradeQuad.exclude (by decide) front11 end11 late12 lo hi law bad cut
  · exact GradeQuad.exclude (by decide) (GradeTier.split small12 early12) end12 late13 lo hi law bad cut
  exact GradeQuad.exclude (by decide) (GradeTier.split small13 early13) end13
    (later (by decide) le_rfl late14) lo hi law bad cut

theorem reduce (lo : 290≤N) (hi : N≤317) (law : Legal (Ground N) F)
    (bad : B N<F.card) (rem : Remains N m) (sel : First N F m c T) :
    N≤309 ∧ 10≤m ∧ m≤14 := by
  have left := GradeTernRun.reduce lo (by omega) law bad rem sel
  unfold GradeTernRun.left at left
  have stop : 8≤m ∧ m≤14 := by split_ifs at left <;> omega
  have cut := sel.sparse (by omega)
  have low : 10≤m := by
    by_contra! small
    rcases (show m=8 ∨ m=9 by omega) with rfl|rfl
    · exact eight lo hi law bad cut
    exact nine lo hi law bad cut
  refine ⟨?_,low,stop.2⟩
  by_contra! big
  exact middle big hi law bad cut low (by split_ifs at left <;> omega)

theorem upper (lo : 310≤N) (hi : N≤317) (law : Legal (Ground N) F) : F.card≤B N := by
  by_contra! bad
  rcases window (by omega) (by omega) law bad with ⟨d,hd,root,_⟩|⟨k,d,U,rem,sel⟩
  · exact GradeChart.common (by omega) (by omega) hd law bad root
  exact (reduce (by omega) hi law bad rem sel).1.not_gt lo

end JSP233.GradeQuadRun
