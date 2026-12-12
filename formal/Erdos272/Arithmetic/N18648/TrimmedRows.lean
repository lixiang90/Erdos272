module

public import Erdos272.Certificates.N18648.StrideCertificate

@[expose] public section
namespace JSP233.StrideWindow
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow IntersectionWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows43 : List Row :=
  [⟨1807,15281,t0,false⟩]
theorem cut43 : Win 43 18648 18729 :=
  certifyCuts (by decide) rows43 [18729] (by decide +kernel) (by decide +kernel)

private def rows44 : List Row :=
  [⟨1850,15147,t1,false⟩,
   ⟨1893,15140,t1,false⟩]
theorem cut44 : Win 44 18648 18729 :=
  certifyCuts (by decide) rows44 [18729] (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [⟨1893,15127,t2,false⟩,
   ⟨1915,15108,t2,true⟩,
   ⟨1981,14995,bridge45,true⟩]
theorem cut45 : Win 45 18648 18729 :=
  certifyCuts (by decide) rows45 [18696,18729] (by decide +kernel) (by decide +kernel)

private def rows46 : List Row :=
  [⟨1941,15045,t4,false⟩,
   ⟨1957,15017,t4,true⟩,
   ⟨1987,14890,bridge45,true⟩,
   ⟨2071,14836,t3,false⟩]
theorem cut46 : Win 46 18648 18729 :=
  certifyCuts (by decide) rows46 [18729] (by decide +kernel) (by decide +kernel)

private def rows47 : List Row :=
  [⟨1795,15008,t6,false⟩,
   ⟨1969,15004,t6,false⟩,
   ⟨2030,14864,bridge47,false⟩,
   ⟨2105,14736,t7,true⟩,
   ⟨2163,14677,t8,false⟩]
theorem cut47 : Win 47 18648 18729 :=
  certifyCuts (by decide) rows47 [18729] (by decide +kernel) (by decide +kernel)

private def rows48 : List Row :=
  [⟨1881,14969,t9,false⟩,
   ⟨1993,14963,t9,false⟩,
   ⟨2041,14838,bridge48,false⟩,
   ⟨2121,14738,t7,true⟩,
   ⟨2210,14571,t11,true⟩,
   ⟨2257,14511,t12,false⟩]
theorem cut48 : Win 48 18648 18729 :=
  certifyCuts (by decide) rows48 [18729] (by decide +kernel) (by decide +kernel)

private def rows49 : List Row :=
  [⟨2032,14879,t15,false⟩,
   ⟨2060,14840,bridge48,false⟩,
   ⟨2109,14715,t16,false⟩,
   ⟨2158,14653,t97,false⟩,
   ⟨2214,14571,t11,true⟩,
   ⟨2249,14462,t18,true⟩,
   ⟨2353,14340,t20,true⟩]
theorem cut49 : Win 49 18648 18729 :=
  certifyCuts (by decide) rows49 [18729] (by decide +kernel) (by decide +kernel)

private def rows50 : List Row :=
  [⟨2059,14810,t25,false⟩,
   ⟨2089,14802,t25,false⟩,
   ⟨2106,14746,bridge50,false⟩,
   ⟨2157,14657,t101,false⟩,
   ⟨2216,14581,t26,false⟩,
   ⟨2231,14533,t17,true⟩,
   ⟨2269,14463,t18,true⟩,
   ⟨2289,14421,ShortLayer.tariff19,true⟩,
   ⟨2361,14304,t20,true⟩,
   ⟨2451,14164,t109,true⟩]
theorem cut50 : Win 50 18648 18729 :=
  certifyCuts (by decide) rows50 [18728,18729] (by decide +kernel) (by decide +kernel)

end JSP233.StrideWindow
