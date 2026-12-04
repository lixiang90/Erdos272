module

public import Erdos272.Certificates.N18863.OverlapWindow
public import Erdos272.Arithmetic.N18863.OverlapSources

@[expose] public section
namespace JSP233.OverlapResult
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows50 : List Row :=
  [⟨1912,15008,t25,false⟩,
   ⟨2100,15002,t25,false⟩,
   ⟨2106,14930,t16,false⟩,
   ⟨2175,14872,t101,false⟩,
   ⟨2231,14771,t102,false⟩,
   ⟨2255,14696,t18,true⟩,
   ⟨2289,14679,t28,false⟩,
   ⟨2309,14570,t20,true⟩,
   ⟨2402,14476,t106,true⟩,
   ⟨2451,14394,t109,false⟩]
theorem cut50 : Win 50 18863 19042 :=
  certify (by decide) rows50 [18864,18868,18872,18878,18886,18899,18910,18920,18936,18952,18970,18990,19008,19034,19042] (by decide +kernel) (by
    simp only [prices,steps,rows50,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.OverlapResult
