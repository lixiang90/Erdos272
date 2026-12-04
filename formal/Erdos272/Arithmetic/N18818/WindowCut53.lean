module

public import Erdos272.Arithmetic.N18818.LayerTariffs

@[expose] public section
namespace JSP233.ShortLayer
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows53 : List Row :=
  [⟨2255,14662,t52,false⟩,
   ⟨2323,14543,t53,false⟩,
   ⟨2379,14406,t54,false⟩,
   ⟨2445,14305,t55,false⟩,
   ⟨2474,14304,t55,false⟩,
   ⟨2507,14242,t39,true⟩,
   ⟨2601,13953,t49,true⟩,
   ⟨2757,13784,t42,false⟩]
theorem cut53 : Win 53 18818 19042 :=
  certify (by decide) rows53 [18819,18822,18828,18834,18840,18848,18859,18870,18881,18896,18912,18928,18948,18970,18996,19020,19042] (by decide +kernel) (by
    simp only [prices,steps,rows53,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.ShortLayer
