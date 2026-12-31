module

public import Erdos272.Graded.N318.GradeChartTail
public import Erdos272.Graded.N400.GradeRange

@[expose] public section
namespace JSP233.GradeChart
open GradeRange (chunk)
set_option maxRecDepth 32000
set_option maxHeartbeats 4800000

def plans1 : List Plan :=
  [(1000,179,497,1000),(950,243,1273,0),(920,284,1664,0),(910,311,2012,0),
   (890,341,2193,0),(880,356,2309,0),(860,400,2800,0),(850,368,1734,1000),
   (830,426,2126,1000),(800,492,2584,0),(770,550,3184,0),(750,555,1742,2000),
   (730,622,3165,0),(725,621,2383,2000),(710,668,2890,2000),(695,704,3507,1000),
   (690,716,3126,3000),(680,765,4415,0),(670,779,4069,2000)]

theorem live1 : ∀ p∈plans1, Good p := by
  apply assemble (R:=76)
  · iterate 10 (apply chunk 7; · as_aux_lemma => decide +kernel)
    decide +kernel
  iterate 7 (apply chunk 45; · as_aux_lemma => decide +kernel)
  decide +kernel
end JSP233.GradeChart
