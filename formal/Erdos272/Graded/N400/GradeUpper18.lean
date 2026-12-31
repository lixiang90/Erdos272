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

theorem at18 : Adjacent 500 698 17 6 :=
  adjacent (s:=23) (k:=15) (h:=618) (ρ:=0)
    [mark 226 1 153,mark 32 2 61,mark 23 3 46,mark 22 4 15,pin 225 5 77]
    [mark 226 1 149,mark 24 2 32,mark 32 2 1]
    [159,250,294,458,496,507,510,519,523,527,531,535,537,539,540] [8,12,16] [11,12,13,14,15,16,22,24,32]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 99 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSeries
