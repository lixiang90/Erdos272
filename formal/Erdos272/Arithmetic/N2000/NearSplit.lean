module

public import Erdos272.Certificates.N2000.SplitBands

@[expose] public section
namespace JSP233.SplitWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows29 : List Row :=
  [mark 55 1 96,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 131,mark 45 2 115,mark 50 2 143,
   mark 55 2 70,mark 40 3 132,mark 45 3 17,mark 40 4 98,
   mark 40 5 6,mark 40 6 13,pin 225 5 221]
theorem band29 : FiniteCuts19227.Band 29 29 2000 2099 :=
  bands (h:=2025) rows29 [17,19,21,22,23,24,25,26,27,40,45,50,55,60,65,70,75,80]
    856 246 [2012,2027,2046,2070,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 55 1 79,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 158,mark 45 2 89,mark 50 2 143,
   mark 55 2 87,mark 40 3 116,mark 45 3 43,mark 40 4 82,
   mark 40 5 32,mark 40 6 1,mark 40 7 10,pin 225 5 194]
theorem band30 : FiniteCuts19227.Band 30 30 2000 2099 :=
  bands (h:=2025) rows30 [17,18,19,20,21,22,23,24,25,26,27,28,40,45,50,55,60,65,70,75,80]
    914 216 [2018,2042,2072,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows31 : List Row :=
  [mark 55 1 41,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 172,mark 45 2 61,mark 50 2 143,
   mark 55 2 125,mark 40 3 80,mark 45 3 71,mark 40 4 91,
   mark 40 5 18,mark 40 6 18,pin 225 5 180]
theorem band31 : FiniteCuts19227.Band 31 31 2000 2099 :=
  bands (h:=2025) rows31 [18,19,21,22,23,24,25,26,27,28,29,40,45,50,55,60,65,70,75,80]
    945 201 [2032,2074,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SplitWindow
