module

public import Erdos272.Certificates.N4500.PrimitiveBands

@[expose] public section
namespace JSP233.PrimitiveWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25 : List Row :=
  [mark 60 1 152,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 500,mark 100 1 308,mark 40 2 160,
   mark 45 2 131,mark 50 2 143,mark 55 2 165,mark 40 3 143,
   pin 225 3 601,pin 225 4 340]
theorem band25 : FiniteCuts19227.Band 25 25 4500 4999 :=
  bands (h:=3645) rows25 [16,18,19,20,21,22,23,40,45,50,55,60,65,70,75,80,90,100]
    865 956 [4516,4536,4563,4592,4624,4662,4704,4748,4792,4838,4888,4936,4984,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows26 : List Row :=
  [mark 60 1 12,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 500,mark 100 1 469,mark 40 2 4,
   mark 45 2 131,mark 50 2 143,mark 55 2 165,mark 60 2 141,
   mark 40 3 295,pin 225 4 780]
theorem band26 : FiniteCuts19227.Band 26 26 4500 4999 :=
  bands (h:=3645) rows26 [17,20,21,22,23,24,40,45,50,55,60,65,70,75,80,90,100]
    1014 806 [4520,4544,4572,4604,4636,4673,4712,4756,4800,4846,4890,4935,4976,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows27 : List Row :=
  [mark 65 1 176,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 502,mark 45 2 107,mark 50 2 143,
   mark 55 2 165,mark 60 2 152,mark 65 2 38,mark 40 3 254,
   mark 45 3 25,mark 40 4 24,pin 225 4 747]
theorem band27 : FiniteCuts19227.Band 27 27 4500 4999 :=
  bands (h:=3645) rows27 [17,19,21,22,23,24,25,40,45,50,55,60,65,70,75,80,90,100]
    1047 773 [4524,4554,4589,4625,4672,4720,4770,4824,4876,4928,4980,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.PrimitiveWindow
