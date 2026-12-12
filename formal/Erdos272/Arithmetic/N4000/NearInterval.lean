module

public import Erdos272.Certificates.N4000.IntervalBands

@[expose] public section
namespace JSP233.IntervalWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows26 : List Row :=
  [mark 60 1 84,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 500,mark 100 1 215,mark 40 2 15,
   mark 45 2 131,mark 50 2 143,mark 55 2 165,mark 60 2 69,
   mark 40 3 265,mark 40 4 20,pin 225 4 669]
theorem band26 : FiniteCuts19227.Band 26 26 4000 4499 :=
  bands (h:=3280) rows26 [16,17,19,20,21,22,23,40,45,50,55,60,65,70,75,80,90,100]
    941 696 [4040,4083,4128,4173,4220,4266,4310,4350,4386,4419,4447,4474,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows27 : List Row :=
  [mark 65 1 136,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 359,mark 45 2 6,mark 50 2 143,
   mark 55 2 165,mark 60 2 152,mark 65 2 77,mark 40 3 123,
   mark 45 3 126,mark 40 4 155,pin 225 5 524]
theorem band27 : FiniteCuts19227.Band 27 27 4000 4499 :=
  bands (h:=3280) rows27 [17,19,21,22,23,24,25,40,45,50,55,60,65,70,75,80,90,100]
    1079 560 [4042,4091,4140,4188,4235,4280,4322,4364,4400,4435,4464,4488,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows28 : List Row :=
  [mark 65 1 136,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 368,mark 50 2 133,mark 55 2 165,
   mark 60 2 152,mark 65 2 77,mark 40 3 128,mark 45 3 131,
   mark 50 3 11,mark 40 4 139,pin 225 5 515]
theorem band28 : FiniteCuts19227.Band 28 28 4000 4499 :=
  bands (h:=3280) rows28 [17,20,22,23,24,25,26,40,45,50,55,60,65,70,75,80,90,100]
    1088 551 [4051,4108,4167,4228,4289,4346,4400,4448,4489,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.IntervalWindow
