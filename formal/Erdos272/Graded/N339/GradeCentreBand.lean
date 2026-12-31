module

public import Erdos272.Graded.N339.GradeGapsBand
public import Erdos272.Graded.N339.GradeCentreEnd
public import Erdos272.Graded.N339.GradeCentreFront
public import Erdos272.Graded.N339.GradeCentreSmall
public import Erdos272.Graded.N339.GradeCentreBoth

@[expose] public section
namespace JSP233.GradeCentreRun
open StarCompletion GradeBelow FirstSparseCut20258
open GradeOrbitBand (lower)
set_option autoImplicit false

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem twelve (lo : 339≤N) (hi : N≤347) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 12 c T) : False := by
  have left : GradeTier.Early 339 347 12 6 10 := by
    intro n F c T P v l h
    exact GradeGapsBand.small12 l (by omega) (F:=F) (c:=c) (T:=T) (P:=P) (v:=v)
  exact GradeArcs.exclude (by decide) (GradeTier.split left early12) end12 at13.previous lo hi law bad cut

theorem thirteen (lo : 339≤N) (hi : N≤346) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 13 c T) : False := by
  have right : GradeTier.Early 339 346 13 12 13 := by
    intro n F c T P v l h
    exact at13.early l (by omega) (F:=F) (c:=c) (T:=T) (P:=P) (v:=v)
  have middle : GradeTier.Middle 339 346 13 := by
    intro n F c T l h
    exact at13.middle l (by omega) (F:=F) (c:=c) (T:=T)
  exact lower (by decide) (GradeTier.split small13 right)
    (fun _ => ⟨middle,GradeGapsBand.at14.previous.onBand le_rfl (by decide)⟩) lo hi law bad cut

theorem upper (lo : 339≤N) (hi : N≤364) (law : Legal (Ground N) F) : F.card≤B N := by
  by_contra! bad
  rcases window (by omega) (by omega) law bad with ⟨d,hd,root,_⟩|⟨k,d,U,rem,sel⟩
  · exact GradeRing.common lo hi hd law bad root
  obtain ⟨stop,split⟩ := GradeGapsBand.reduce (by omega) hi law bad rem sel
  unfold GradeGapsBand.left at split
  rw [ite_eq_right (by omega : ¬N<318),ite_eq_right (by omega : ¬N<339)] at split
  rcases split with rfl|⟨rfl,h⟩
  · exact twelve lo stop law bad (sel.sparse (by omega))
  exact thirteen lo h law bad (sel.sparse (by omega))

end JSP233.GradeCentreRun
