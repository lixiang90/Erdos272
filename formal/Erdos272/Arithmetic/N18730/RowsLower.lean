module

public import Erdos272.Arithmetic.N18730.RepricedColumns

@[expose] public section
namespace JSP233.IntersectionWindow
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows43 : List Row :=
  [⟨1765,15333,t0,false⟩,
   ⟨1807,15328,t0,false⟩]
theorem cut43 : Win 43 18730 19042 :=
  certify (by decide) rows43 [19042] (by decide +kernel) (by decide +kernel)

private def rows44 : List Row :=
  [⟨1850,15232,t1,false⟩,
   ⟨1893,15214,t1,false⟩]
theorem cut44 : Win 44 18730 19042 :=
  certify (by decide) rows44 [18856,19042] (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [⟨1893,15206,t2,false⟩,
   ⟨1915,15189,t2,true⟩,
   ⟨1981,15076,bridge45,true⟩]
theorem cut45 : Win 45 18730 19042 :=
  certify (by decide) rows45 [18780,18864,18998,19042] (by decide +kernel) (by
    simp only [prices,steps,rows45,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

private def rows46 : List Row :=
  [⟨1846,15138,t4,false⟩,
   ⟨1941,15134,t4,false⟩,
   ⟨1957,15110,t4,true⟩,
   ⟨1984,15024,bridge45,true⟩,
   ⟨2071,14914,t5,true⟩]
theorem cut46 : Win 46 18730 19042 :=
  certify (by decide) rows46 [18824,18966,19042] (by decide +kernel) (by
    simp only [prices,steps,rows46,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

private def rows47 : List Row :=
  [⟨1933,15098,t6,false⟩,
   ⟨1969,15092,t6,false⟩,
   ⟨2030,14980,bridge47,false⟩,
   ⟨2105,14854,t7,true⟩,
   ⟨2163,14759,t8,true⟩]
theorem cut47 : Win 47 18730 19042 :=
  certify (by decide) rows47 [18798,18900,19036,19042] (by decide +kernel) (by
    simp only [prices,steps,rows47,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

private def rows48 : List Row :=
  [⟨1993,15050,t9,false⟩,
   ⟨2041,14943,bridge48,false⟩,
   ⟨2116,14844,t7,true⟩,
   ⟨2121,14760,t11,false⟩,
   ⟨2176,14693,t11,true⟩,
   ⟨2210,14608,t96,true⟩,
   ⟨2257,14604,t96,false⟩]
theorem cut48 : Win 48 18730 19042 :=
  certify (by decide) rows48 [18750,18774,18808,18848,18900,18960,19032,19042] (by decide +kernel) (by
    simp only [prices,steps,rows48,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.IntersectionWindow
