module

public import Erdos272.Certificates.N18863.LocalTariff

@[expose] public section
namespace JSP233.OverlapSources
open PopulationFloors20258 WindowCertificate Compressed.Tariffs LocalTariff
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def table48 : PopulationTariff20258.Table :=
  [(.marks 48 9 49 false,950), (.marks 48 17 53 false,250), (.marks 49 18 53 false,1750), (.marks 53 18 53 false,300)] ++
  clip (columns 48 [some (8,40), some (11,39), some (13,39), some (16,38),
    some (20,36), some (24,34)]) t10.source.plan.table

private theorem small48 : Window (revise t10.source.plan 6000 table48) [] 48 53 :=
  window (g:=IndividualFloors20258.prices) (by decide +kernel)

theorem valid48 : (revise t10.source.plan 6000 table48).Valid :=
  LocalTariff.valid (p:=t10.source.plan) (z:=54) (head:=6000) (table:=table48)
    t10.sound (Nat.le_refl 6000) (by rfl) small48

def bridge48 : Tariff := ⟨⟨revise t10.source.plan 6000 table48, []⟩, valid48⟩

end JSP233.OverlapSources
