module

public import Erdos272.Arithmetic.N18818.LayerTariffs

@[expose] public section
namespace JSP233.ShortLayer
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows50 : List Row :=
  [⟨2059,14972,t25,false⟩,
   ⟨2100,14964,t25,false⟩,
   ⟨2106,14894,t16,false⟩,
   ⟨2150,14835,t101,false⟩,
   ⟨2175,14770,t26,false⟩,
   ⟨2231,14732,t102,false⟩,
   ⟨2269,14658,t18,true⟩,
   ⟨2289,14618,tariff19,true⟩,
   ⟨2309,14532,t20,true⟩,
   ⟨2361,14438,t106,true⟩,
   ⟨2451,14347,t109,true⟩]
theorem cut50 : Win 50 18818 19042 :=
  certify (by decide) rows50 [18818,18820,18824,18830,18840,18855,18875,18900,18930,18968,19012,19042] (by decide +kernel) (by
    simp only [prices,steps,rows50,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.ShortLayer
