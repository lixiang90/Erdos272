module

public import Erdos272.Certificates.N18863.OverlapWindow
public import Erdos272.Arithmetic.N18863.OverlapSources

@[expose] public section
namespace JSP233.OverlapResult
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows51 : List Row :=
  [⟨1751,14918,t33,false⟩,
   ⟨2143,14909,t33,false⟩,
   ⟨2158,14888,t101,false⟩,
   ⟨2201,14770,t34,false⟩,
   ⟨2235,14762,t113,false⟩,
   ⟨2278,14679,t35,false⟩,
   ⟨2313,14625,t36,false⟩,
   ⟨2351,14538,t37,false⟩,
   ⟨2382,14505,t106,true⟩,
   ⟨2410,14413,t39,false⟩,
   ⟨2551,14199,t40,true⟩]
theorem cut51 : Win 51 18863 19042 :=
  certify (by decide) rows51 [18924,19000,19042] (by decide +kernel) (by
    simp only [prices,steps,rows51,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

private def rows52 : List Row :=
  [⟨2197,14799,t43,false⟩,
   ⟨2220,14764,t34,false⟩,
   ⟨2285,14666,t44,false⟩,
   ⟨2353,14551,t45,false⟩,
   ⟨2369,14531,t37,false⟩,
   ⟨2441,14401,t47,false⟩,
   ⟨2552,14175,t49,false⟩,
   ⟨2653,14016,t42,false⟩]
theorem cut52 : Win 52 18863 19042 :=
  certify (by decide) rows52 [18904,18952,19008,19042] (by decide +kernel) (by
    simp only [prices,steps,rows52,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.OverlapResult
