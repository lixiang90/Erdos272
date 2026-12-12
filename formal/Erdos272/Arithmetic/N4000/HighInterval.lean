module

public import Erdos272.Certificates.N4000.IntervalBands

@[expose] public section
namespace JSP233.IntervalWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows29 : List Row :=
  [mark 65 1 100,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 397,mark 50 2 106,mark 55 2 165,
   mark 60 2 152,mark 65 2 114,mark 40 3 85,mark 45 3 131,
   mark 50 3 38,mark 40 4 160,mark 40 5 4,pin 225 5 487]
theorem band29 : FiniteCuts19227.Band 29 29 4000 4499 :=
  bands (h:=3280) rows29 [17,19,21,22,23,24,25,26,27,40,45,50,55,60,65,70,75,80,90,100]
    1141 522 [4061,4128,4199,4268,4336,4401,4461,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 65 1 81,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 425,mark 50 2 79,mark 55 2 165,
   mark 60 2 152,mark 65 2 133,mark 40 3 67,mark 45 3 131,
   mark 50 3 65,mark 40 4 144,mark 40 5 28,pin 225 5 459]
theorem band30 : FiniteCuts19227.Band 30 31 4000 4499 :=
  bands (h:=3280) rows30 [18,19,21,22,23,24,25,26,27,28,40,45,50,55,60,65,70,75,80,90,100]
    1199 493 [4025,4054,4086,4119,4152,4186,4224,4260,4298,4335,4368,4400,4428,4452,4474,4495,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows32 : List Row :=
  [mark 65 1 50,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 465,mark 50 2 34,mark 55 2 165,
   mark 60 2 152,mark 65 2 163,mark 40 3 23,mark 45 3 131,
   mark 50 3 110,mark 40 4 145,mark 40 5 29,mark 40 6 9,
   pin 225 5 418]
theorem band32 : FiniteCuts19227.Band 32 33 4000 4499 :=
  bands (h:=3280) rows32 [19,21,22,23,24,25,26,27,28,29,40,45,50,55,60,65,70,75,80,90,100]
    1285 450 [4044,4092,4144,4200,4260,4320,4380,4437,4488,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.IntervalWindow
