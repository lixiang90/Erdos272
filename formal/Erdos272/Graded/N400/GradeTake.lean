module

public import Erdos272.Graded.N400.GradeTake11
public import Erdos272.Graded.N400.GradeTake12
public import Erdos272.Graded.N400.GradeTake13
public import Erdos272.Graded.N400.GradeTake14
public import Erdos272.Graded.N400.GradeTake15
public import Erdos272.Graded.N400.GradeTake16
public import Erdos272.Graded.N400.GradeTake17
public import Erdos272.Graded.N400.GradeTake18
public import Erdos272.Graded.N400.GradeTake19
public import Erdos272.Graded.N400.GradeTake20
public import Erdos272.Graded.N400.GradeFinal20
public import Erdos272.Graded.N400.GradeRise14

@[expose] public section
namespace JSP233.GradeTake
open GradeTier StarCompletion GradeWindow FirstSparseCut20258 PrivatePairExistence
set_option autoImplicit false

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem cut12 (lo : 394≤N) (hi : N≤499) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 12 c T) : False :=
  GradeTier.exclude (by decide) at12.early at12.middle
    at13.previous lo hi law bad cut

theorem cut13 (lo : 394≤N) (hi : N≤499) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 13 c T) : False :=
  GradeTier.exclude (by decide) (GradeTier.split small13 at13.early) at13.middle
    at14.previous lo hi law bad cut

theorem cut14 (lo : 394≤N) (hi : N≤499) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 14 c T) : False :=
  GradeTier.exclude (by decide) (GradeTier.split small14 at14.early) at14.middle
    at15.previous lo hi law bad cut

theorem cut15 (lo : 394≤N) (hi : N≤499) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 15 c T) : False :=
  GradeTier.exclude (by decide) (GradeTier.split small15 at15.early) at15.middle
    at16.previous lo hi law bad cut

theorem cut16 (lo : 394≤N) (hi : N≤499) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 16 c T) : False :=
  GradeTier.exclude (by decide) at16.early at16.middle
    at17.previous lo hi law bad cut

theorem cut17 (lo : 394≤N) (hi : N≤499) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 17 c T) : False :=
  GradeTier.exclude (by decide) at17.early at17.middle
    at18.previous lo hi law bad cut

theorem cut18 (lo : 394≤N) (hi : N≤499) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 18 c T) : False :=
  GradeTier.exclude (by decide) at18.early at18.middle
    at19.previous lo hi law bad cut

theorem cut19 (lo : 394≤N) (hi : N≤499) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 19 c T) : False :=
  GradeTier.exclude (by decide) at19.early at19.middle
    at20.previous lo hi law bad cut

theorem cut20 (lo : 394≤N) (hi : N≤499) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 20 c T) : False :=
  GradeTier.exclude (by decide) at20.early at20.middle
    (GradeSeries.last20.onBand (by decide) (by decide)) lo hi law bad cut

end JSP233.GradeTake
