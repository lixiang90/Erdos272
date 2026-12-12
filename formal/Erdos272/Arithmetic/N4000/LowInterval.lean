module

public import Erdos272.Certificates.N4000.IntervalBands

@[expose] public section
namespace JSP233.IntervalWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19 : List Row :=
  [mark 40 1 375,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 41,pin 225 2 1565]
theorem band19 : FiniteCuts19227.Band 19 20 4000 4499 :=
  bands (h:=3280) rows19 [13,16,17,40,45,50,55,60,65,70,75,80]
    112 1528 [4082,4175,4271,4368,4458,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows21 : List Row :=
  [mark 40 1 310,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 106,mark 40 2 44,pin 225 2 1501]
theorem band21 : FiniteCuts19227.Band 21 21 4000 4499 :=
  bands (h:=3280) rows21 [13,15,16,17,18,19,40,45,50,55,60,65,70,75,80]
    170 1469 [4085,4181,4280,4384,4482,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows22 : List Row :=
  [mark 50 1 94,mark 55 1 165,mark 60 1 152,mark 65 1 213,
   mark 70 1 166,mark 75 1 236,mark 80 1 223,mark 90 1 386,
   mark 40 2 347,mark 45 2 131,mark 50 2 50,pin 225 3 998]
theorem band22 : FiniteCuts19227.Band 22 22 4000 4499 :=
  bands (h:=3280) rows22 [15,17,18,19,20,40,45,50,55,60,65,70,75,80,90]
    634 1005 [4066,4136,4205,4273,4340,4400,4452,4498,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.IntervalWindow
