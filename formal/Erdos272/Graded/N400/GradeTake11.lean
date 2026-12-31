module

public import Erdos272.Graded.N400.GradeStop9
public import Erdos272.Graded.N400.GradeStop10
public import Erdos272.Graded.N400.GradeStop11
public import Erdos272.Graded.N400.GradeStop12
public import Erdos272.Graded.N400.GradeTake12

@[expose] public section
namespace JSP233.GradeTake
open GradeTier StarCompletion GradeWindow FirstSparseCut20258 PrivatePairExistence
set_option autoImplicit false

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem cut9 (lo : 394≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 9 c T) : False :=
  GradeTier.exclude (by decide) front9.1 front9.2
    at10.previous lo hi law bad cut

theorem cut10 (lo : 394≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 10 c T) : False :=
  GradeTier.exclude (by decide) at10.early at10.middle
    at11.previous lo hi law bad cut

theorem cut11 (lo : 394≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 11 c T) : False :=
  GradeTier.exclude (by decide) at11.early at11.middle
    (at12.previous.join GradeSeries.at12.previous) lo hi law bad cut

end JSP233.GradeTake
