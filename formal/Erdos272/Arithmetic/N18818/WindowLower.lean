module

public import Erdos272.Arithmetic.N18818.LayerTariffs

@[expose] public section
namespace JSP233.ShortLayer
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows43 : List Row :=
  [⟨1807,15425,t0,false⟩]
theorem cut43 : Win 43 18818 19042 :=
  certify (by decide) rows43 [19042] (by decide +kernel) (by decide +kernel)

private def rows44 : List Row :=
  [⟨1850,15309,t1,false⟩,
   ⟨1893,15291,t1,false⟩]
theorem cut44 : Win 44 18818 19042 :=
  certify (by decide) rows44 [19000,19042] (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [⟨1893,15285,t2,false⟩,
   ⟨1915,15266,t2,true⟩,
   ⟨1981,15153,bridge45,true⟩]
theorem cut45 : Win 45 18818 19042 :=
  certify (by decide) rows45 [18922,19042] (by decide +kernel) (by decide +kernel)

private def rows46 : List Row :=
  [⟨1846,15217,t4,false⟩,
   ⟨1941,15213,t4,false⟩,
   ⟨1957,15189,t4,true⟩,
   ⟨1984,15110,bridge45,true⟩,
   ⟨2071,14993,t5,true⟩]
theorem cut46 : Win 46 18818 19042 :=
  certify (by decide) rows46 [18960,19042] (by decide +kernel) (by decide +kernel)

private def rows47 : List Row :=
  [⟨1933,15177,t6,false⟩,
   ⟨1969,15171,t6,false⟩,
   ⟨2030,15066,bridge47,false⟩,
   ⟨2071,14940,t7,true⟩,
   ⟨2105,14939,t7,true⟩,
   ⟨2163,14838,t8,true⟩]
theorem cut47 : Win 47 18818 19042 :=
  certify (by decide) rows47 [18932,19042] (by decide +kernel) (by decide +kernel)

private def rows48 : List Row :=
  [⟨1993,15125,t9,false⟩,
   ⟨2041,15023,bridge48,false⟩,
   ⟨2116,14925,t7,true⟩,
   ⟨2121,14843,t11,false⟩,
   ⟨2176,14776,t11,true⟩,
   ⟨2210,14691,t96,true⟩,
   ⟨2257,14687,t96,false⟩]
theorem cut48 : Win 48 18818 19042 :=
  certify (by decide) rows48 [18860,18912,18976,19042] (by decide +kernel) (by
    simp only [prices,steps,rows48,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.ShortLayer
