module

public import Erdos272.Certificates.N18863.OverlapWindow
public import Erdos272.Arithmetic.N18863.OverlapSources

@[expose] public section
namespace JSP233.OverlapResult
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows49 : List Row :=
  [⟨2045,15079,t15,false⟩,
   ⟨2060,15033,bridge47,true⟩,
   ⟨2143,14930,t16,false⟩,
   ⟨2188,14834,t17,false⟩,
   ⟨2214,14767,t18,false⟩,
   ⟨2249,14697,t18,true⟩,
   ⟨2305,14573,t20,true⟩,
   ⟨2353,14567,t20,false⟩]
theorem cut49 : Win 49 18863 19042 :=
  certify (by decide) rows49 [18872,18880,18892,18903,18918,18936,18956,18978,19004,19035,19042] (by decide +kernel) (by
    simp only [prices,steps,rows49,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.OverlapResult
