module

public import Erdos272.Graded.N365.GradeBandBelow12
public import Erdos272.Graded.N365.GradeBandBelow14
public import Erdos272.Graded.N365.GradeBandBelow16
public import Erdos272.Graded.N365.GradeBandBelow18
public import Erdos272.Graded.N365.GradeBandBelow20
import all Erdos272.Graded.N400.GradeTier

@[expose] public section
namespace JSP233.GradeBandBelow
open GradeTier GradeWindow StarCompletion FirstSparseCut20258 PrivatePairExistence
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Below 400 the pad is the identity. We can check a short interval
independently of the weights used above it. -/
private theorem narrow {a m N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (bounds : 365≤a ∧ 9≤m ∧ m≤20)
    (early : Early a 393 m 6 m) (middle : Middle a 393 m) (later : Later a 393 m)
    (lo : a≤N) (hi : N≤393) (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : Cut N F m c T) : False := by
  obtain ⟨P,hp,len,least⟩ := GradeBelow.shortest (by omega) (by omega) law bad cut (by omega)
  have same : GradePad.endpoints (GradePad.group m) N=(N,N) := by
    have table : [0,1,2,3,4].all (fun g => (List.range' 365 29).all fun n =>
        decide (GradePad.endpoints g n=(n,n)))=true := by decide +kernel
    have key : GradePad.group m ∈ [0,1,2,3,4] := by unfold GradePad.group; split_ifs <;> simp
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table _ key) N
      (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  have start : GradeOmit.baseline true N m=N := by simp [GradeOmit.baseline,GradePad.left,same]
  have fixed : GradeOmit.endpoint true N m=N := by simp [GradeOmit.endpoint,GradePad.right,same]
  exact GradeTier.excludeAt (by omega) early (fun _ => ⟨middle,later⟩) lo hi law
    ⟨fixed,N,by omega,start.le,le_rfl,law,bad⟩ cut hp len least

/-- Split at any prefix position, retaining the actual cut in both estimates. -/
private theorem merge {a b m v : ℕ} (short : Early a b m 6 v) (long : Early a b m (v+1) m) :
    Early a b m 6 m := by
  intro n F c T P u lo hi law bad cut hp len top least start last um frame
  by_cases small : u≤v
  · exact short lo hi law bad cut hp len top least start small um frame
  exact long lo hi law bad cut hp len top least (by omega) last um frame

/-- The last five cuts use the same certificates throughout the
range in which the common-point argument is complete. -/
theorem upper_cuts {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 365≤N) (hi : N≤393) (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : Cut N F m c T) (low : 16≤m) (high : m≤20) : False := by
  have cases : m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact narrow (by decide) (merge small16 at16.early) at16.middle at17.previous lo hi law bad cut
  · exact narrow (by decide) at17.early at17.middle at18.previous lo hi law bad cut
  · exact narrow (by decide) at18.early at18.middle at19.previous lo hi law bad cut
  · exact narrow (by decide) at19.early at19.middle at20.previous lo hi law bad cut
  · exact narrow (by decide) at20.early at20.middle last20 lo hi law bad cut

theorem central {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 383≤N) (hi : N≤393) (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : Cut N F m c T) (low : 9≤m) (high : m≤20) : False := by
  have cases : m=9 ∨ m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ 16≤m := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|last
  · exact narrow (by decide) front9.1 front9.2 at10.previous lo hi law bad cut
  · exact narrow (by decide) at10.early at10.middle at11.previous lo hi law bad cut
  · exact narrow (by decide) at11.early at11.middle at12.previous lo hi law bad cut
  · exact narrow (by decide) (GradeTier.split small12 large12) at12.middle at13.previous lo hi law bad cut
  · exact narrow (by decide) (GradeTier.split small13 large13) at13.middle at14.previous lo hi law bad cut
  · exact narrow (by decide) (GradeTier.split small14 at14.early) at14.middle at15.previous lo hi law bad cut
  · exact narrow (by decide) (GradeTier.split small15 at15.early) at15.middle
      (at16.previous.onBand (by decide : 365≤383) le_rfl) lo hi law bad cut
  · exact upper_cuts (by omega) hi law bad cut last high

end JSP233.GradeBandBelow
