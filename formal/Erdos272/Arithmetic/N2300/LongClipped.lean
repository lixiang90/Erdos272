module

public import Erdos272.Certificates.N2300.ClippedBands

@[expose] public section
namespace JSP233.ClippedWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows34 : List Row :=
  [mark 60 1 13,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 334,mark 50 2 66,mark 55 2 165,
   mark 60 2 140,mark 45 3 123,mark 50 3 78,mark 40 4 79,
   mark 45 4 9,mark 40 5 42,mark 40 6 18,mark 40 7 17,
   mark 40 8 2,mark 40 9 3,pin 225 5 170]
theorem band34 : FiniteCuts19227.Band 34 36 2300 2599 :=
  bands (h:=2400) rows34 [19,20,21,22,23,24,25,26,27,28,29,31,32,40,45,50,55,60,65,70,75,80,90]
    1206 197 [2327,2364,2412,2473,2550,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List Row :=
  [mark 65 1 130,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 418,mark 55 2 150,mark 60 2 152,mark 65 2 84,
   mark 45 3 23,mark 50 3 143,mark 55 3 16,mark 45 4 104,
   mark 40 5 31,mark 45 5 5,mark 40 6 47,mark 40 7 3,
   mark 40 8 17,pin 225 5 86]
theorem band37 : FiniteCuts19227.Band 37 44 2300 2599 :=
  bands (h:=2400) rows37 [21,22,23,25,26,27,28,29,31,32,33,34,35,40,45,50,55,60,65,70,75,80,90]
    1518 100 [2378,2484,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [mark 65 1 29,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 3,mark 55 2 63,mark 60 2 152,
   mark 65 2 184,mark 50 3 50,mark 55 3 102,mark 45 4 15,
   mark 50 4 93,mark 45 5 24]
theorem band45 : FiniteCuts19227.Band 45 113 2300 2599 :=
  bands (h:=2400) rows45 [30,35,38,39,40,41,42,43,45,50,55,60,65,70,75,80,90,100]
    2400 0 [2465,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.ClippedWindow
