module

public import Erdos272.Arithmetic.N18818.LayerTariffs

@[expose] public section
namespace JSP233.ShortLayer
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows51 : List Row :=
  [⟨1851,14878,t33,false⟩,
   ⟨2143,14868,t33,false⟩,
   ⟨2158,14848,t101,false⟩,
   ⟨2201,14728,t34,false⟩,
   ⟨2235,14720,t113,false⟩,
   ⟨2278,14637,t35,false⟩,
   ⟨2313,14583,t36,false⟩,
   ⟨2351,14495,t37,false⟩,
   ⟨2382,14462,t106,true⟩,
   ⟨2410,14368,t39,false⟩,
   ⟨2551,14155,t40,true⟩]
theorem cut51 : Win 51 18818 19042 :=
  certify (by decide) rows51 [18872,18937,19008,19042] (by decide +kernel) (by
    simp only [prices,steps,rows51,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

private def rows52 : List Row :=
  [⟨2197,14757,t43,false⟩,
   ⟨2220,14724,t34,false⟩,
   ⟨2285,14625,t44,false⟩,
   ⟨2353,14508,t45,false⟩,
   ⟨2369,14487,t37,false⟩,
   ⟨2441,14357,t47,false⟩,
   ⟨2552,14130,t49,false⟩,
   ⟨2653,13972,t42,false⟩]
theorem cut52 : Win 52 18818 19042 :=
  certify (by decide) rows52 [18852,18894,18941,18996,19042] (by decide +kernel) (by
    simp only [prices,steps,rows52,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.ShortLayer
