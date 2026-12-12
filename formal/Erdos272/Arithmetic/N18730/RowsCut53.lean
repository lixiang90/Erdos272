module

public import Erdos272.Arithmetic.N18730.RepricedColumns

@[expose] public section
namespace JSP233.IntersectionWindow
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows53 : List Row :=
  [⟨1665,14590,t52,false⟩,
   ⟨2255,14574,t52,false⟩,
   ⟨2323,14471,t53,false⟩,
   ⟨2379,14332,t54,false⟩,
   ⟨2445,14230,t55,false⟩,
   ⟨2466,14228,t55,false⟩,
   ⟨2476,14175,bridge53,true⟩,
   ⟨2601,13950,t57,false⟩,
   ⟨2757,13691,t42,false⟩]
theorem cut53 : Win 53 18730 19042 :=
  certify (by decide) rows53 [18747,18768,18790,18816,18844,18876,18912,18952,18996,19040,19042] (by decide +kernel) (by
    simp only [prices,steps,rows53,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.IntersectionWindow
