module

public import Erdos272.Graded.N339.GradeGapsEight
public import Erdos272.Graded.N339.GradeGaps9
public import Erdos272.Graded.N339.GradeGaps10
public import Erdos272.Graded.N339.GradeGaps11First
public import Erdos272.Graded.N339.GradeGaps11Last
public import Erdos272.Graded.N339.GradeGapsOuter
public import Erdos272.Graded.N339.GradeGaps12
public import Erdos272.Graded.N339.GradeGaps13
public import Erdos272.Graded.N339.GradeGaps14
public import Erdos272.Graded.N339.GradeGaps15
public import Erdos272.Graded.N339.GradeArcsBand

@[expose] public section
namespace JSP233.GradeGapsBand
open StarCompletion GradeBelow FirstSparseCut20258
open GradeOrbitBand (lower)
set_option autoImplicit false

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem wings (lo : 339≤N) (hi : N≤353) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (low : 9≤m) (high : m≤15) :
    m=12 ∨ m=13 := by
  have cases : m=9 ∨ m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (lower (by decide) front9.1 (fun _ => ⟨front9.2,at10.previous⟩) lo hi law bad cut).elim
  · exact (lower (by decide) at10.early (fun _ => ⟨at10.middle,late11⟩) lo hi law bad cut).elim
  · exact (GradeArcs.exclude (by decide) (GradeTier.split small11 early11) end11 late12 lo hi law bad cut).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (lower (by decide) at14.early (fun _ => ⟨at14.middle,at15.previous⟩) lo hi law bad cut).elim
  exact (lower (by decide) at15.early (fun _ =>
      ⟨at15.middle,GradeReach.at16.previous.onBand (by decide) (by decide)⟩) lo hi law bad cut).elim

theorem thirteen (lo : 347≤N) (hi : N≤353) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 13 c T) : False :=
  lower (by decide) (GradeTier.split small13 at13.early)
    (fun _ => ⟨at13.middle,at14.previous.onBand (by decide) le_rfl⟩) lo hi law bad cut

theorem twelve (lo : 348≤N) (hi : N≤353) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 12 c T) : False := by
  have left : GradeTier.Early 348 353 12 6 10 := by
    intro n F c T P v l h
    exact small12 (by omega) h (F:=F) (c:=c) (T:=T) (P:=P) (v:=v)
  exact GradeArcs.exclude (by decide) (GradeTier.split left early12) end12
    (at13.previous.onBand (by decide) le_rfl) lo hi law bad cut

def left (n m : ℕ) :=
  if n<318 then 8≤m ∧ m≤15 else if n<339 then 9≤m ∧ m≤15
  else m=12 ∨ m=13 ∧ n≤346

theorem reduce (lo : 290≤N) (hi : N≤364) (law : Legal (Ground N) F) (bad : B N<F.card)
    (rem : Remains N m) (sel : First N F m c T) : N≤347 ∧ left N m := by
  obtain ⟨stop,top⟩ := GradeArcs.reduce lo hi law bad rem sel
  have cut := sel.sparse (by omega)
  have low := rem.1
  unfold bottom at low
  rw [ite_eq_left (by omega : N<354)] at low
  unfold left
  split
  · omega
  next large =>
    have lb : 9≤m := by
      by_contra! h
      obtain rfl : m=8 := by omega
      exact eight (by omega) stop law bad cut
    split
    · omega
    rcases wings (by omega) stop law bad cut lb top with rfl|rfl
    · have : N≤347 := by by_contra! h; exact twelve h stop law bad cut
      exact ⟨this,.inl rfl⟩
    have : N≤346 := by by_contra! h; exact thirteen h stop law bad cut
    exact ⟨by omega,.inr ⟨rfl,this⟩⟩

theorem upper (lo : 348≤N) (hi : N≤364) (law : Legal (Ground N) F) : F.card≤B N := by
  by_contra! bad
  rcases window (by omega) (by omega) law bad with ⟨d,hd,root,_⟩|⟨k,d,U,rem,sel⟩
  · exact GradeRing.common (by omega) hi hd law bad root
  have := (reduce (by omega) hi law bad rem sel).1
  omega

end JSP233.GradeGapsBand
