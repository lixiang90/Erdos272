module

public import Erdos272.Certificates.N3000.LatticeBands

@[expose] public section
namespace JSP233.LatticeWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows43 : List Row :=
  [mark 75 1 135,mark 80 1 223,mark 90 1 500,mark 100 1 553,
   mark 225 1 106,mark 60 2 30,mark 65 2 213,mark 70 2 166,
   mark 75 2 102,mark 55 3 107,mark 60 3 123,mark 50 4 78,
   mark 55 4 59,mark 50 5 66,mark 45 6 67,mark 45 7 27,
   mark 40 8 3,mark 45 8 25,mark 40 9 10,pin 225 5 5]
theorem band43 : FiniteCuts19227.Band 43 52 3000 3399 :=
  bands (h:=3060) rows43 [25,27,29,31,32,33,34,35,36,37,38,39,40,41,45,50,55,60,65,70,75,80,90,100]
    2870 5 [3399]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows53 : List Row :=
  [mark 75 1 112,mark 80 1 223,mark 90 1 500,mark 100 1 553,
   mark 225 1 110,mark 65 2 205,mark 70 2 166,mark 75 2 124,
   mark 55 3 49,mark 60 3 152,mark 65 3 8,mark 55 4 84]
theorem band53 : FiniteCuts19227.Band 53 113 3000 3399 :=
  bands (h:=3060) rows53 [37,45,47,48,49,50,51,55,60,65,70,75,80,90,100]
    3060 0 [3399]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.LatticeWindow
