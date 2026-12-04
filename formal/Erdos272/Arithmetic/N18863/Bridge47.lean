module

public import Erdos272.Certificates.N18863.LocalTariff

@[expose] public section
namespace JSP233.OverlapSources
open PopulationFloors20258 WindowCertificate Compressed.Tariffs LocalTariff
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def table47 : PopulationTariff20258.Table :=
  [(.marks 47 5 47 false,1900), (.marks 47 11 50 false,500), (.marks 47 17 53 false,700), (.marks 49 17 53 false,1650)] ++
  clip (columns 47 [some (6,41), some (9,40), some (11,40), some (14,39),
    some (17,38), some (20,37), some (24,35)]) t7.source.plan.table

private theorem small47 : Window (revise t7.source.plan 6000 table47) [] 47 53 :=
  window (g:=IndividualFloors20258.prices) (by decide +kernel)

theorem valid47 : (revise t7.source.plan 6000 table47).Valid :=
  LocalTariff.valid (p:=t7.source.plan) (z:=54) (head:=6000) (table:=table47)
    t7.sound (Nat.le_refl 6000) (by rfl) small47

def bridge47 : Tariff := ⟨⟨revise t7.source.plan 6000 table47, []⟩, valid47⟩

end JSP233.OverlapSources
