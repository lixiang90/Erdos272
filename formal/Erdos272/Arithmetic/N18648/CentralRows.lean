module

public import Erdos272.Arithmetic.N18730.RepricedColumns

@[expose] public section
namespace JSP233.StrideWindow
open ClusterWindow PopulationRanges20258 Compressed.Tariffs OverlapSources OverlapWindow IntersectionWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def rows51 : List Row :=
  [⟨2001,14725,t33,false⟩,
   ⟨2143,14714,t33,false⟩,
   ⟨2158,14693,t101,false⟩,
   ⟨2201,14569,t34,false⟩,
   ⟨2235,14559,t113,false⟩,
   ⟨2278,14474,t35,false⟩,
   ⟨2313,14420,t36,false⟩,
   ⟨2338,14324,t37,false⟩,
   ⟨2382,14287,t106,true⟩,
   ⟨2410,14195,t39,false⟩,
   ⟨2551,13993,t40,true⟩]
theorem cut51 : Win 51 18648 18729 :=
  certify (by decide) rows51 [18659,18672,18690,18715,18729] (by decide +kernel) (by
    simp only [prices,steps,rows51,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

private def rows52 : List Row :=
  [⟨2197,14606,t43,false⟩,
   ⟨2220,14568,t34,false⟩,
   ⟨2285,14468,t44,false⟩,
   ⟨2353,14346,t45,false⟩,
   ⟨2369,14323,t37,false⟩,
   ⟨2441,14191,t47,false⟩,
   ⟨2552,13948,t49,false⟩,
   ⟨2653,13806,t42,false⟩]
theorem cut52 : Win 52 18648 18729 :=
  certify (by decide) rows52 [18655,18664,18672,18684,18699,18718,18729] (by decide +kernel) (by
    simp only [prices,steps,rows52,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

private def rows53 : List Row :=
  [⟨1769,14516,t52,false⟩,
   ⟨2255,14498,t52,false⟩,
   ⟨2323,14395,t53,false⟩,
   ⟨2379,14254,t54,false⟩,
   ⟨2445,14151,t55,false⟩,
   ⟨2466,14148,t55,false⟩,
   ⟨2476,14093,bridge53,true⟩,
   ⟨2601,13863,t57,false⟩,
   ⟨2757,13611,t42,false⟩]
theorem cut53 : Win 53 18648 18729 :=
  certify (by decide) rows53 [18654,18661,18668,18676,18685,18696,18708,18720,18729] (by decide +kernel) (by
    simp only [prices,steps,rows53,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel)

end JSP233.StrideWindow
