module

public import Erdos272.Certificates.N4500.PrimitiveBands

@[expose] public section
namespace JSP233.PrimitiveWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21 : List Row :=
  [mark 40 1 353,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 22,pin 225 2 1727]
theorem band21 : FiniteCuts19227.Band 21 22 4500 4999 :=
  bands (h:=3645) rows21 [15,18,19,40,45,50,55,60,65,70,75,80,90]
    133 1689 [4530,4564,4607,4655,4707,4769,4836,4905,4975,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows23 : List Row :=
  [mark 50 1 9,mark 55 1 165,mark 60 1 152,mark 65 1 213,
   mark 70 1 166,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 148,mark 40 2 336,mark 45 2 131,mark 50 2 135,
   pin 225 3 1100]
theorem band23 : FiniteCuts19227.Band 23 23 4500 4999 :=
  bands (h:=3645) rows23 [15,17,19,20,21,40,45,50,55,60,65,70,75,80,90,100]
    718 1104 [4545,4596,4653,4715,4784,4853,4921,4992,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows24 : List Row :=
  [mark 50 1 5,mark 55 1 165,mark 60 1 152,mark 65 1 213,
   mark 70 1 166,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 154,mark 40 2 327,mark 45 2 131,mark 50 2 139,
   pin 225 3 1094]
theorem band24 : FiniteCuts19227.Band 24 24 4500 4999 :=
  bands (h:=3645) rows24 [16,19,20,21,22,40,45,50,55,60,65,70,75,80,90,100]
    722 1100 [4528,4560,4599,4642,4691,4745,4800,4860,4920,4980,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.PrimitiveWindow
