module

public import Erdos272.Graded.N400.GradeSeries

@[expose] public section
namespace JSP233.GradeSeries
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem at20 : Adjacent 500 698 19 6 :=
  adjacent (s:=32) (k:=17) (h:=576) (ρ:=0)
    [mark 226 1 248,mark 26 2 7,mark 34 2 39,mark 25 3 41,mark 24 4 19,pin 225 5 48]
    [mark 226 1 32,mark 26 2 34]
    [256,318,365,430,471,478,483,494,497,506,510,514,518,522,524,526,527] [14,18] [11,12,13,14,15,16,17,18,24,26,34]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 99 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSeries
