module

public import Erdos272.Graded.N400.GradeStop12
public import Erdos272.Graded.N400.GradeChain13
public import Erdos272.Graded.N400.GradeCarry14
public import Erdos272.Graded.N400.GradeUpper15
public import Erdos272.Graded.N400.GradeUpper16
public import Erdos272.Graded.N400.GradeUpper17
public import Erdos272.Graded.N400.GradeUpper18
public import Erdos272.Graded.N400.GradeUpper19
public import Erdos272.Graded.N400.GradeUpper20
public import Erdos272.Graded.N400.GradeFinal20

@[expose] public section
namespace JSP233.GradeSeries
open GradeTier StarCompletion GradeWindow FirstSparseCut20258 PrivatePairExistence
set_option autoImplicit false

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem upper (lo : 500≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (left : 12≤m) (right : m≤20) : False := by
  have cuts : m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 := by omega
  rcases cuts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact GradeTier.exclude (by decide) at12.early at12.middle at13.previous lo hi law bad cut
  · exact GradeTier.exclude (by decide) at13.early at13.middle at14.previous lo hi law bad cut
  · exact GradeTier.exclude (by decide) at14.early at14.middle at15.previous lo hi law bad cut
  · exact GradeTier.exclude (by decide) at15.early at15.middle at16.previous lo hi law bad cut
  · exact GradeTier.exclude (by decide) at16.early at16.middle at17.previous lo hi law bad cut
  · exact GradeTier.exclude (by decide) at17.early at17.middle at18.previous lo hi law bad cut
  · exact GradeTier.exclude (by decide) at18.early at18.middle at19.previous lo hi law bad cut
  · exact GradeTier.exclude (by decide) at19.early at19.middle at20.previous lo hi law bad cut
  · exact GradeTier.exclude (by decide) at20.early at20.middle (last20.onBand (by decide) (by decide)) lo hi law bad cut

end JSP233.GradeSeries
