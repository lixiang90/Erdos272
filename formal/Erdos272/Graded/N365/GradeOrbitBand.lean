module

public import Erdos272.Graded.N365.GradeBandBelow
public import Erdos272.Graded.N365.GradeOrbitRow10
public import Erdos272.Graded.N365.GradeOrbitRow12
public import Erdos272.Graded.N365.GradeOrbitRow13
public import Erdos272.Graded.N365.GradeOrbitRow14
public import Erdos272.Graded.N365.GradeOrbitRow15
import all Erdos272.Graded.N400.GradeTier

@[expose] public section
namespace JSP233.GradeOrbitBand
open GradeTier GradeWindow StarCompletion FirstSparseCut20258 PrivatePairExistence
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

variable {a b N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

/-- Every size below 400 is its own endpoint. -/
theorem lower (bounds : 290≤a ∧ b≤399 ∧ 7≤m ∧ m≤23)
    (early : Early a b m 6 m) (tail : 9≤m ∧ m≤20 → Middle a b m ∧ Later a b m)
    (lo : a≤N) (hi : N≤b) (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : Cut N F m c T) : False := by
  obtain ⟨P,hp,len,least⟩ := GradeBelow.shortest (by omega) (by omega) law bad cut (by omega)
  have same : GradePad.endpoints (GradePad.group m) N=(N,N) := by
    have table : [0,1,2,3,4].all (fun g => (List.range' 290 110).all fun n =>
        decide (GradePad.endpoints g n=(n,n)))=true := by decide +kernel
    have key : GradePad.group m ∈ [0,1,2,3,4] := by unfold GradePad.group; split_ifs <;> simp
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table _ key) N
      (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  have start : GradeOmit.baseline true N m=N := by simp [GradeOmit.baseline,GradePad.left,same]
  have fixed : GradeOmit.endpoint true N m=N := by simp [GradeOmit.endpoint,GradePad.right,same]
  exact GradeTier.excludeAt (by omega) early tail lo hi law
    ⟨fixed,N,by omega,start.le,le_rfl,law,bad⟩ cut hp len least

theorem central (lo : 365≤N) (hi : N≤382) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (low : 9≤m) (high : m≤20) : False := by
  have cases : m=9 ∨ m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ 16≤m := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|last
  · exact lower (by decide) front9.1 (fun _ => ⟨front9.2,at10.previous⟩) lo hi law bad cut
  · exact lower (by decide) at10.early (fun _ => ⟨at10.middle,at11.previous⟩) lo hi law bad cut
  · exact lower (by decide) at11.early (fun _ => ⟨at11.middle,at12.previous⟩) lo hi law bad cut
  · exact lower (by decide) at12.early (fun _ => ⟨at12.middle,at13.previous⟩) lo hi law bad cut
  · exact lower (by decide) at13.early (fun _ => ⟨at13.middle,at14.previous⟩) lo hi law bad cut
  · exact lower (by decide) at14.early (fun _ => ⟨at14.middle,at15.previous⟩) lo hi law bad cut
  · exact lower (by decide) (GradeTier.split small15 at15.early) (fun _ =>
      ⟨at15.middle,GradeBandBelow.at16.previous.onBand le_rfl (by decide)⟩) lo hi law bad cut
  · exact GradeBandBelow.upper_cuts lo (by omega) law bad cut last high

end JSP233.GradeOrbitBand
