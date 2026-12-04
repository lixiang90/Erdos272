module

public import Erdos272.Certificates.N18863.OverlapWindow
public import Erdos272.Arithmetic.N18863.OverlapSources

@[expose] public section
namespace JSP233.OverlapResult
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows53 : List Row :=
  [⟨2255,14704,t52,false⟩,
   ⟨2323,14585,t53,false⟩,
   ⟨2379,14449,t54,false⟩,
   ⟨2445,14350,t55,false⟩,
   ⟨2474,14348,t55,false⟩,
   ⟨2507,14286,t39,true⟩,
   ⟨2601,14001,t49,true⟩,
   ⟨2757,13828,t42,false⟩]
theorem cut53 : Win 53 18863 19042 :=
  certify (by decide) rows53 [18872,18885,18900,18916,18936,18960,18984,19008,19036,19042] (by decide +kernel) (by
    simp only [prices,steps,rows53,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.OverlapResult
