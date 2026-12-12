module

public import Erdos272.Certificates.N3000.LatticeBands

@[expose] public section
namespace JSP233.LatticeWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17 : List Row :=
  [mark 40 1 379,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 213,mark 70 1 166,mark 75 1 175,
   mark 40 2 23,pin 225 2 1448]
theorem band17 : FiniteCuts19227.Band 17 20 3000 3399 :=
  bands (h:=3060) rows17 [11,13,14,15,40,45,50,55,60,65,70,75]
    103 1426 [3135,3282,3399]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows21 : List Row :=
  [mark 55 1 48,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 223,mark 90 1 473,mark 40 2 116,
   mark 45 2 131,mark 50 2 143,mark 55 2 117,mark 40 3 237,
   pin 225 4 690]
theorem band21 : FiniteCuts19227.Band 21 24 3000 3399 :=
  bands (h:=3060) rows21 [13,15,16,17,18,19,40,45,50,55,60,65,70,75,80,90]
    796 734 [3087,3178,3267,3352,3399]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows25 : List Row :=
  [mark 60 1 1,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 500,mark 100 1 166,mark 45 2 42,
   mark 50 2 143,mark 55 2 165,mark 60 2 151,mark 40 3 155,
   mark 45 3 89,mark 40 4 147,pin 225 5 497]
theorem band25 : FiniteCuts19227.Band 25 28 3000 3399 :=
  bands (h:=3060) rows25 [15,16,17,18,19,20,21,22,23,40,45,50,55,60,65,70,75,80,90,100]
    981 549 [3090,3190,3296,3399]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.LatticeWindow
