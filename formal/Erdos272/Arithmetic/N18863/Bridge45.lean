module

public import Erdos272.Certificates.N18863.LocalTariff

@[expose] public section
namespace JSP233.OverlapSources
open PopulationFloors20258 WindowCertificate Compressed.Tariffs LocalTariff
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def table45 : PopulationTariff20258.Table :=
  [(.marks 45 7 49 false,2200), (.marks 49 7 49 false,6100), (.marks 49 16 53 false,2600)] ++
  clip (columns 45 [some (3,42), some (5,42), none, some (10,41),
    some (12,41), some (15,40), some (18,39), some (21,38), some (25,36)]) t3.source.plan.table

private theorem small45 : Window (revise t3.source.plan 6000 table45) [] 45 53 :=
  window (g:=Credit19227.prices) (by decide +kernel)

theorem valid45 : (revise t3.source.plan 6000 table45).Valid :=
  LocalTariff.valid (p:=t3.source.plan) (z:=54) (head:=6000) (table:=table45)
    t3.sound (Nat.le_refl 6000) (by rfl) small45

def bridge45 : Tariff := ⟨⟨revise t3.source.plan 6000 table45, []⟩, valid45⟩

end JSP233.OverlapSources
