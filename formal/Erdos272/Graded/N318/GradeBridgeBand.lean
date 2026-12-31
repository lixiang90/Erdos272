module

public import Erdos272.Graded.N318.GradeDeltaBand
public import Erdos272.Graded.N318.GradeBridgeOuter
public import Erdos272.Graded.N318.GradeBridgeSmall
public import Erdos272.Graded.N318.GradeBridgeBoth
public import Erdos272.Graded.N318.GradeBridgeLow
public import Erdos272.Graded.N318.GradeBridgeParts

@[expose] public section
namespace JSP233.GradeBridgeRun
open StarCompletion GradeBelow FirstSparseCut20258
open GradeOrbitBand (lower)
set_option autoImplicit false

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem fifteen (lo : 290≤N) (hi : N≤309) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 15 c T) : False :=
  lower (by decide) at15.early (fun _ =>
    ⟨at15.middle,GradeReach.at16.previous.onBand le_rfl (by decide)⟩) lo hi law bad cut

theorem join {a b p q u : ℕ} (first : GradeTier.Early a b m p q)
    (last : GradeTier.Early a b m (q+1) u) : GradeTier.Early a b m p u := by
  intro n F c T P v lo hi law bad cut hp len top least start stop vm frame
  rcases le_or_gt v q with h|h
  · exact first lo hi law bad cut hp len top least start h vm frame
  exact last lo hi law bad cut hp len top least (by omega) stop vm frame

theorem fourteen (lo : 310≤N) (hi : N≤338) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 14 c T) : False := by
  by_cases high : 318≤N
  · exact lower (by decide) (GradeTier.split small14 at14.early) (fun _ =>
      ⟨at14.middle,GradeDeltaRun.at15.previous.onBand (by decide) le_rfl⟩) high hi law bad cut
  have long : GradeTier.Early 310 317 14 13 14 := by
    intro n F c T P v l h
    exact at14Low.early (by omega) h (F:=F) (c:=c) (T:=T) (P:=P) (v:=v)
  have mid : GradeTier.Middle 310 317 14 := by
    intro n F c T l h
    exact at14Low.middle (by omega) h (F:=F) (c:=c) (T:=T)
  exact lower (by decide) (GradeTier.split (join small14Left small14Right) long)
    (fun _ => ⟨mid,GradeDeltaRun.at15.previous.onBand le_rfl (by decide)⟩) lo (by omega) law bad cut

def left (n m : ℕ) :=
  if n<310 then 8≤m ∧ m≤14 else if n<318 then 8≤m ∧ m≤13 else 11≤m ∧ m≤13

theorem reduce (lo : 290≤N) (hi : N≤338) (law : Legal (Ground N) F)
    (bad : B N<F.card) (rem : Remains N m) (sel : First N F m c T) : left N m := by
  have old := GradeDeltaRun.reduce lo hi law bad rem sel
  unfold GradeDeltaRun.left at old
  have cut := sel.sparse (by split_ifs at old <;> omega)
  unfold left
  split
  · rw [ite_eq_left (by omega : N<310)] at old
    by_contra! h
    obtain rfl : m=15 := by omega
    exact fifteen lo (by omega) law bad cut
  have sm : m≤13 := by
    by_contra! h
    obtain rfl : m=14 := by split_ifs at old <;> omega
    exact fourteen (by omega) hi law bad cut
  split_ifs at old ⊢ <;> omega

end JSP233.GradeBridgeRun
