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

theorem at19 : Adjacent 500 698 18 6 :=
  adjacent (s:=26) (k:=16) (h:=596) (ρ:=0)
    [mark 226 1 167,mark 33 2 36,mark 24 3 43,mark 23 4 17,pin 225 5 62]
    [mark 226 1 115,mark 25 2 42,mark 33 2 14]
    [183,227,282,421,484,489,500,503,512,516,520,524,528,530,532,533] [9,15,17] [11,12,13,14,15,16,17,23,25,33]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 99 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSeries
