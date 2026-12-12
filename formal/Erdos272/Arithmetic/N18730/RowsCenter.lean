module

public import Erdos272.Arithmetic.N18730.RepricedColumns

@[expose] public section
namespace JSP233.IntersectionWindow
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows51 : List Row :=
  [⟨1901,14799,t33,false⟩,
   ⟨2143,14788,t33,false⟩,
   ⟨2158,14767,t101,false⟩,
   ⟨2201,14646,t34,false⟩,
   ⟨2235,14637,t113,false⟩,
   ⟨2278,14553,t35,false⟩,
   ⟨2313,14497,t36,false⟩,
   ⟨2338,14405,t37,false⟩,
   ⟨2382,14370,t106,true⟩,
   ⟨2410,14278,t39,false⟩,
   ⟨2551,14071,t40,true⟩]
theorem cut51 : Win 51 18730 19042 :=
  certify (by decide) rows51 [18761,18801,18851,18906,18968,19038,19042] (by decide +kernel) (by
    simp only [prices,steps,rows51,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

private def rows52 : List Row :=
  [⟨2197,14678,t43,false⟩,
   ⟨2220,14643,t34,false⟩,
   ⟨2285,14544,t44,false⟩,
   ⟨2353,14423,t45,false⟩,
   ⟨2369,14402,t37,false⟩,
   ⟨2441,14270,t47,false⟩,
   ⟨2552,14033,t49,false⟩,
   ⟨2653,13886,t42,false⟩]
theorem cut52 : Win 52 18730 19042 :=
  certify (by decide) rows52 [18750,18772,18800,18830,18865,18904,18950,19000,19042] (by decide +kernel) (by
    simp only [prices,steps,rows52,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.IntersectionWindow
