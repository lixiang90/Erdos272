module

public import Erdos272.Arithmetic.N18818.LayerTariffs
public import Erdos272.Certificates.N18818.CappedWindow

@[expose] public section
namespace JSP233.ShortLayer
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows49 : List Row :=
  [⟨2045,15043,t15,false⟩,
   ⟨2060,14995,bridge47,true⟩,
   ⟨2109,14893,t16,false⟩,
   ⟨2158,14845,t97,false⟩,
   ⟨2188,14767,t11,true⟩,
   ⟨2227,14730,t18,false⟩,
   ⟨2249,14621,tariff19,true⟩,
   ⟨2305,14537,t20,true⟩,
   ⟨2348,14531,t20,false⟩]
theorem cut49 : Win 49 18818 19042 :=
  CappedWindow.chain49 rows49 [18832,18850,18872,18898,18924,18956,18990,19032,19042] (by decide +kernel) (by
    simp only [CappedWindow.checks49,CappedWindow.checks49From,steps,rows49,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.ShortLayer
