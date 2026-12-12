module

public import Erdos272.Certificates.N3000.LatticeBands

@[expose] public section
namespace JSP233.LatticeWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows29 : List Row :=
  [mark 65 1 151,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 236,mark 50 2 120,mark 55 2 165,
   mark 60 2 152,mark 65 2 63,mark 40 3 81,mark 45 3 131,
   mark 50 3 24,mark 40 4 149,mark 40 5 6,mark 40 6 13,
   pin 225 5 428]
theorem band29 : FiniteCuts19227.Band 29 32 3000 3399 :=
  bands (h:=3060) rows29 [17,19,21,22,23,24,25,26,27,40,45,50,55,60,65,70,75,80,90,100]
    1088 475 [3076,3168,3276,3397,3399]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows33 : List Row :=
  [mark 65 1 52,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 323,mark 50 2 32,mark 55 2 165,
   mark 60 2 152,mark 65 2 161,mark 45 3 111,mark 50 3 111,
   mark 40 4 123,mark 45 4 20,mark 40 5 27,mark 40 6 22,
   mark 40 7 5,pin 225 5 340]
theorem band33 : FiniteCuts19227.Band 33 36 3000 3399 :=
  bands (h:=3060) rows33 [19,21,22,23,24,25,26,27,28,29,31,40,45,50,55,60,65,70,75,80,90,100]
    1280 379 [3080,3184,3312,3399]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List Row :=
  [mark 70 1 98,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 446,mark 55 2 62,mark 60 2 152,mark 65 2 213,
   mark 70 2 69,mark 50 3 133,mark 55 3 104,mark 45 4 127,
   mark 50 4 11,mark 40 5 31,mark 45 5 5,mark 40 6 47,
   mark 40 7 3,mark 40 8 17,pin 225 5 218]
theorem band37 : FiniteCuts19227.Band 37 42 3000 3399 :=
  bands (h:=3060) rows37 [21,22,23,25,26,27,28,29,31,32,33,34,35,40,45,50,55,60,65,70,75,80,90,100]
    1560 244 [3116,3270,3399]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.LatticeWindow
