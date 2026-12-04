module

public import Erdos272.Certificates.N18863.OverlapWindow
public import Erdos272.Arithmetic.N18863.OverlapSources

@[expose] public section
namespace JSP233.OverlapResult
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows43 : List Row :=
  [⟨1807,15477,t0,false⟩]
theorem cut43 : Win 43 18863 19042 :=
  certify (by decide) rows43 [19042] (by decide +kernel) (by decide +kernel)

private def rows44 : List Row :=
  [⟨1850,15347,t1,false⟩,
   ⟨1893,15336,t1,false⟩]
theorem cut44 : Win 44 18863 19042 :=
  certify (by decide) rows44 [19042] (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [⟨1893,15323,t2,false⟩,
   ⟨1915,15306,t2,true⟩,
   ⟨1981,15193,bridge45,true⟩]
theorem cut45 : Win 45 18863 19042 :=
  certify (by decide) rows45 [18996,19042] (by decide +kernel) (by decide +kernel)

private def rows46 : List Row :=
  [⟨1846,15257,t4,false⟩,
   ⟨1941,15253,t4,false⟩,
   ⟨1957,15229,t4,true⟩,
   ⟨1984,15152,bridge45,true⟩,
   ⟨2071,15034,t5,true⟩]
theorem cut46 : Win 46 18863 19042 :=
  certify (by decide) rows46 [19026,19042] (by decide +kernel) (by decide +kernel)

private def rows47 : List Row :=
  [⟨1887,15215,t6,false⟩,
   ⟨1969,15211,t6,false⟩,
   ⟨2030,15108,bridge47,false⟩,
   ⟨2071,14982,t7,true⟩,
   ⟨2105,14981,t7,true⟩,
   ⟨2163,14880,t8,true⟩]
theorem cut47 : Win 47 18863 19042 :=
  certify (by decide) rows47 [18992,19042] (by decide +kernel) (by decide +kernel)

/-- Isolate the exact population step, using the repaired table directly. -/
theorem population_2001_2002 : PopulationRanges20258.Segment 47 18863 18978 2001 2002 :=
  WindowCertificate.row_sound (r:=⟨2002,80,OverlapSources.bridge47⟩) (by decide) (by decide +kernel)

private def rows48 : List Row :=
  [⟨1993,15164,t9,false⟩,
   ⟨2041,15064,bridge48,false⟩,
   ⟨2116,14966,t7,true⟩,
   ⟨2121,14886,t11,false⟩,
   ⟨2176,14818,t11,true⟩,
   ⟨2210,14734,t96,true⟩,
   ⟨2257,14730,t96,false⟩]
theorem cut48 : Win 48 18863 19042 :=
  certify (by decide) rows48 [18916,18984,19042] (by decide +kernel) (by
    simp only [prices,steps,rows48,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.OverlapResult
