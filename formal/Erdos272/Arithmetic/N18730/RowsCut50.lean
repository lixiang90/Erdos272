module

public import Erdos272.Arithmetic.N18730.RepricedColumns

@[expose] public section
namespace JSP233.IntersectionWindow
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows50 : List Row :=
  [⟨2059,14899,t25,false⟩,
   ⟨2089,14893,t25,false⟩,
   ⟨2106,14854,bridge50,false⟩,
   ⟨2150,14763,t101,false⟩,
   ⟨2175,14700,t26,false⟩,
   ⟨2221,14663,t102,false⟩,
   ⟨2250,14608,t103,false⟩,
   ⟨2269,14572,t28,false⟩,
   ⟨2289,14545,ShortLayer.tariff19,true⟩,
   ⟨2309,14461,t20,true⟩,
   ⟨2361,14365,t106,true⟩,
   ⟨2451,14256,t109,true⟩]
theorem cut50 : Win 50 18730 19042 :=
  certify (by decide) rows50 [18752,18780,18812,18852,18900,18960,19032,19042] (by decide +kernel) (by
    simp only [prices,steps,rows50,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

private def endpointRows : List Row := [⟨2122,14924,bridge50,false⟩]

/-- Direct payment across the original break in the chain, with room to spare. -/
theorem population18817 : Segment 50 18817 18817 2099 2122 :=
  covered_segment (by decide) endpointRows 2099
    (covered_of_steps endpointRows 2099 (by decide +kernel) (by decide +kernel))

end JSP233.IntersectionWindow
