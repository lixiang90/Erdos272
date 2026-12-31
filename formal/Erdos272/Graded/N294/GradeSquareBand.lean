module

public import Erdos272.Graded.N310.GradePeakBand
public import Erdos272.Graded.N294.GradeSquareLeft14
public import Erdos272.Graded.N294.GradeSquareRight14
public import Erdos272.Graded.N294.GradeSquareLate13
public import Erdos272.Graded.N294.GradeSquareLate12
public import Erdos272.Graded.N294.GradeSquareLate11
public import Erdos272.Graded.N294.GradeSquareLeft13
public import Erdos272.Graded.N294.GradeSquareSmall11
public import Erdos272.Graded.N294.GradeSquareSmall12
public import Erdos272.Graded.N294.GradeSquareTen
public import Erdos272.Graded.N294.GradeSquareEnd10
public import Erdos272.Graded.N294.GradeSquareEnd11
public import Erdos272.Graded.N294.GradeSquareEnd12
public import Erdos272.Graded.N294.GradeSquareEnd13
public import Erdos272.Graded.N294.GradeSquareEarly11
public import Erdos272.Graded.N294.GradeSquareEarly12
public import Erdos272.Graded.N294.GradeSquareEarly13
public import Erdos272.Graded.N294.GradeSquareMid13
public import Erdos272.Graded.N294.GradeSquareRight13

@[expose] public section
namespace JSP233.GradeSquareRun
open StarCompletion GradeBelow FirstSparseCut20258
open GradeTier (Early)
open GradeBridgeRun (join)
open GradeQuadRun (later)
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem restrict {a b i j u v : ℕ} (left : a≤u) (right : v≤b)
    (h : Early a b m i j) : Early u v m i j := by
  intro n F c T P w lo hi
  exact h (left.trans lo) (hi.trans right) (F:=F) (c:=c) (T:=T) (P:=P) (v:=w)

theorem fourteen (lo : 290≤N) (hi : N≤309) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 14 c T) : False := by
  have long : Early 290 309 14 13 14 :=
    restrict le_rfl (by decide) GradeBridgeRun.at14Low.early
  have mid : GradeTier.Middle 290 309 14 := by
    intro n F c T l h
    exact GradeBridgeRun.at14Low.middle l (by omega) (F:=F) (c:=c) (T:=T)
  exact GradeOrbitBand.lower (by decide) (GradeTier.split (join left14 right14) long)
    (fun _ => ⟨mid,GradeBridgeRun.at15.previous⟩) lo hi law bad cut

theorem middle (lo : 294≤N) (hi : N≤309) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (low : 10≤m) (high : m≤13) : False := by
  rcases (show m=10 ∨ m=11 ∨ m=12 ∨ m=13 by omega) with rfl|rfl|rfl|rfl
  · exact GradeQuad.exclude (by decide) (restrict (by decide) le_rfl front10) end10
      (later (by decide) le_rfl late11) lo hi law bad cut
  · exact GradeQuad.exclude (by decide)
      (GradeTier.split (restrict (by decide) le_rfl small11) early11) end11
      (later (by decide) le_rfl late12) lo hi law bad cut
  · exact GradeQuad.exclude (by decide)
      (GradeTier.split (restrict (by decide) le_rfl small12) early12) end12
      (later (by decide) le_rfl late13) lo hi law bad cut
  have low13 : Early 294 309 13 6 11 := join (restrict (by decide) le_rfl left13)
    (join mid13 (restrict (by decide) le_rfl right13))
  exact GradeQuad.exclude (by decide) (GradeTier.split low13 early13) end13
    (later (by decide) (by decide) GradeQuadRun.late14) lo hi law bad cut

theorem reduce (lo : 290≤N) (hi : N≤317) (law : Legal (Ground N) F)
    (bad : B N<F.card) (rem : Remains N m) (sel : First N F m c T) :
    N≤293 ∧ 10≤m ∧ m≤13 := by
  obtain ⟨top,low,high⟩ := GradeQuadRun.reduce lo hi law bad rem sel
  have cut := sel.sparse (by omega)
  by_cases eq : m=14
  · subst m
    exact (fourteen lo top law bad cut).elim
  refine ⟨?_,low,by omega⟩
  by_contra! big
  exact middle big top law bad cut low (by omega)

theorem upper (lo : 294≤N) (hi : N≤317) (law : Legal (Ground N) F) : F.card≤B N := by
  by_contra! bad
  rcases window (by omega) (by omega) law bad with ⟨d,hd,root,_⟩|⟨k,d,U,rem,sel⟩
  · exact GradeChart.common (by omega) (by omega) hd law bad root
  exact (reduce (by omega) hi law bad rem sel).1.not_gt lo

end JSP233.GradeSquareRun
