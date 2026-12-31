module

public import Erdos272.Graded.N318.GradeChartTail
public import Erdos272.Graded.N400.GradeRange

@[expose] public section
namespace JSP233.GradeChart
open GradeRange (chunk)
set_option maxRecDepth 32000
set_option maxHeartbeats 4800000

def plans2 : List Plan :=
  [(665,757,2128,3000),(655,772,1753,5000),(645,800,2400,3000),(640,826,3304,1000),
   (635,828,2736,3000),(630,867,3782,1000),(625,882,3639,2000),(620,909,4295,1000),
   (615,937,4932,0),(605,968,5294,0),(600,984,5050,0),(585,1034,5692,68),
   (580,1040,5250,2000),(575,1081,6270,162),(570,979,1706,8000),(565,1045,3144,5000),
   (550,1138,4966,2000),(510,1353,8568,706),(405,1945,12846,1890)]

theorem live2 : ∀ p∈plans2, Good p := by
  apply assemble (R:=76)
  · iterate 10 (apply chunk 7; · as_aux_lemma => decide +kernel)
    decide +kernel
  iterate 7 (apply chunk 45; · as_aux_lemma => decide +kernel)
  decide +kernel
end JSP233.GradeChart
