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

theorem at16 : Adjacent 500 698 15 6 :=
  adjacent (s:=20) (k:=13) (h:=744) (ρ:=0)
    [mark 226 1 183,mark 30 2 88,mark 21 3 56,mark 29 3 2,mark 20 4 17,pin 225 5 119]
    [mark 226 1 184,mark 22 2 9,mark 30 2 22]
    [190,316,373,560,594,603,607,611,615,619,621,623,624] [8,11,14] [9,10,11,12,13,14,20,21,22,29]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 99 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSeries
