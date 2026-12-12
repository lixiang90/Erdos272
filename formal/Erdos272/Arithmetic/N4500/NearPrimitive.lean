module

public import Erdos272.Certificates.N4500.PrimitiveBands

@[expose] public section
namespace JSP233.PrimitiveWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows28 : List Row :=
  [mark 65 1 27,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 553,mark 225 1 107,mark 50 2 84,
   mark 55 2 165,mark 60 2 152,mark 65 2 187,mark 40 3 110,
   mark 45 3 131,mark 50 3 59,mark 40 4 158,pin 225 5 588]
theorem band28 : FiniteCuts19227.Band 28 28 4500 4999 :=
  bands (h:=3645) rows28 [17,20,22,23,24,25,26,40,45,50,55,60,65,70,75,80,90,100]
    1198 623 [4528,4560,4599,4641,4688,4736,4787,4844,4896,4949,4998,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows29 : List Row :=
  [mark 70 1 160,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 553,mark 225 1 132,mark 50 2 60,mark 55 2 165,
   mark 60 2 152,mark 65 2 213,mark 70 2 7,mark 40 3 70,
   mark 45 3 131,mark 50 3 83,mark 40 4 179,pin 225 5 563]
theorem band29 : FiniteCuts19227.Band 29 29 4500 4999 :=
  bands (h:=3645) rows29 [17,20,22,23,24,25,26,27,40,45,50,55,60,65,70,75,80,90,100]
    1235 597 [4544,4596,4653,4717,4785,4857,4929,4998,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 70 1 138,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 553,mark 225 1 164,mark 50 2 30,mark 55 2 165,
   mark 60 2 152,mark 65 2 213,mark 70 2 29,mark 40 3 49,
   mark 45 3 131,mark 50 3 114,mark 40 4 163,mark 40 5 28,
   pin 225 5 532]
theorem band30 : FiniteCuts19227.Band 30 30 4500 4999 :=
  bands (h:=3645) rows30 [18,19,21,22,23,24,25,26,27,28,40,45,50,55,60,65,70,75,80,90,100]
    1297 565 [4550,4608,4675,4744,4818,4899,4979,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.PrimitiveWindow
