module

public import Erdos272.Certificates.N4000.IntervalBands

@[expose] public section
namespace JSP233.IntervalWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23 : List Row :=
  [mark 50 1 70,mark 55 1 165,mark 60 1 152,mark 65 1 213,
   mark 70 1 166,mark 75 1 236,mark 80 1 223,mark 90 1 405,
   mark 40 2 336,mark 45 2 131,mark 50 2 74,pin 225 3 979]
theorem band23 : FiniteCuts19227.Band 23 23 4000 4499 :=
  bands (h:=3280) rows23 [15,17,19,20,21,40,45,50,55,60,65,70,75,80,90]
    651 988 [4053,4109,4168,4229,4288,4344,4395,4440,4484,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows24 : List Row :=
  [mark 60 1 115,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 500,mark 100 1 178,mark 40 2 60,
   mark 45 2 131,mark 50 2 143,mark 55 2 165,mark 60 2 37,
   mark 40 3 268,pin 225 4 705]
theorem band24 : FiniteCuts19227.Band 24 24 4000 4499 :=
  bands (h:=3280) rows24 [15,17,19,20,21,22,40,45,50,55,60,65,70,75,80,90,100]
    908 731 [4038,4080,4120,4160,4200,4240,4277,4311,4342,4368,4395,4419,4440,4456,4470,4480,4488,4496,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows25 : List Row :=
  [mark 60 1 93,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 500,mark 100 1 184,mark 40 2 40,
   mark 45 2 131,mark 50 2 143,mark 55 2 165,mark 60 2 59,
   mark 40 3 263,pin 225 4 699]
theorem band25 : FiniteCuts19227.Band 25 25 4000 4499 :=
  bands (h:=3280) rows25 [16,18,19,20,21,22,23,40,45,50,55,60,65,70,75,80,90,100]
    913 726 [4044,4092,4140,4187,4233,4279,4324,4365,4401,4435,4463,4486,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.IntervalWindow
