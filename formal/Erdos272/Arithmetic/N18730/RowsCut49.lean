module

public import Erdos272.Arithmetic.N18730.RepricedColumns
public import Erdos272.Certificates.N18818.CappedWindow

@[expose] public section
namespace JSP233.IntersectionWindow
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows49 : List Row :=
  [⟨2032,14967,t15,false⟩,
   ⟨2060,14940,bridge48,false⟩,
   ⟨2109,14818,t16,false⟩,
   ⟨2158,14766,t97,false⟩,
   ⟨2188,14688,t11,true⟩,
   ⟨2227,14648,t18,false⟩,
   ⟨2249,14540,ShortLayer.tariff19,true⟩,
   ⟨2305,14451,t20,true⟩,
   ⟨2348,14445,t20,false⟩]
theorem cut49 : Win 49 18730 19042 :=
  CappedWindow.chain49From (base:=1000) (by decide) rows49 [18730,18732,18733,18735,18738,18742,18747,18752,18758,18765,18772,18780,18792,18801,18812,18825,18840,18859,18879,18900,18924,18954,18984,19020,19042] (by decide +kernel) (by
    simp only [CappedWindow.checks49From,steps,rows49,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.IntersectionWindow
