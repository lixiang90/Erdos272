module

public import Erdos272.Certificates.N2000.SplitBands

@[expose] public section
namespace JSP233.SplitWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows32 : List Row :=
  [mark 55 1 46,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 200,mark 45 2 43,mark 50 2 143,
   mark 55 2 120,mark 40 3 70,mark 45 3 89,mark 40 4 83,
   mark 40 5 32,mark 40 6 11,mark 40 7 12,pin 225 5 152]
theorem band32 : FiniteCuts19227.Band 32 33 2000 2099 :=
  bands (h:=2025) rows32 [19,21,22,23,24,25,26,27,28,29,40,45,50,55,60,65,70,75,80]
    1006 170 [2028,2067,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows34 : List Row :=
  [mark 60 1 126,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 34,mark 50 2 116,mark 55 2 165,
   mark 60 2 27,mark 40 3 11,mark 45 3 131,mark 50 3 28,
   mark 40 4 69,mark 40 5 42,mark 40 6 18,mark 40 7 17,
   mark 40 8 2,mark 40 9 3,pin 225 5 95]
theorem band34 : FiniteCuts19227.Band 34 36 2000 2099 :=
  bands (h:=2025) rows34 [19,20,21,22,23,24,25,26,27,28,29,31,32,40,45,50,55,60,65,70,75,80,90]
    1198 106 [2078,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List Row :=
  [mark 60 1 29,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 118,mark 50 2 35,mark 55 2 165,
   mark 60 2 124,mark 45 3 41,mark 50 3 109,mark 45 4 86,
   mark 40 5 31,mark 45 5 5,mark 40 6 47,mark 40 7 3,
   mark 40 8 17,pin 225 5 11]
theorem band37 : FiniteCuts19227.Band 37 44 2000 2099 :=
  bands (h:=2025) rows37 [21,22,23,25,26,27,28,29,31,32,33,34,35,40,45,50,55,60,65,70,75,80,90]
    1717 12 [2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [mark 60 1 4,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 128,mark 50 2 23,mark 55 2 165,
   mark 60 2 149,mark 45 3 1,mark 50 3 120,mark 45 4 39]
theorem band45 : FiniteCuts19227.Band 45 113 2000 2099 :=
  bands (h:=2025) rows45 [31,38,40,41,43,45,50,55,60,65,70,75,80,90]
    2025 0 [2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SplitWindow
