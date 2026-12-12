module

public import Erdos272.Certificates.N2000.SplitBands

@[expose] public section
namespace JSP233.SplitWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23 : List Row :=
  [mark 50 1 34,mark 55 1 165,mark 60 1 152,mark 65 1 213,
   mark 70 1 166,mark 75 1 236,mark 80 1 36,mark 40 2 91,
   mark 45 2 131,mark 50 2 110,mark 40 3 150,mark 40 4 96,
   pin 225 5 315]
theorem band23 : FiniteCuts19227.Band 23 23 2000 2099 :=
  bands (h:=2025) rows23 [13,14,15,16,17,18,19,20,21,40,45,50,55,60,65,70,75,80]
    664 347 [2016,2037,2060,2085,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows24 : List Row :=
  [mark 50 1 30,mark 55 1 165,mark 60 1 152,mark 65 1 213,
   mark 70 1 166,mark 75 1 236,mark 80 1 42,mark 40 2 82,
   mark 45 2 131,mark 50 2 114,mark 40 3 163,mark 40 4 83,
   pin 225 5 309]
theorem band24 : FiniteCuts19227.Band 24 24 2000 2099 :=
  bands (h:=2025) rows24 [15,16,17,18,19,20,21,22,40,45,50,55,60,65,70,75,80]
    670 341 [2016,2037,2061,2088,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows25 : List Row :=
  [mark 55 1 160,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 61,mark 40 2 49,mark 45 2 131,
   mark 50 2 143,mark 55 2 6,mark 40 3 158,mark 40 4 96,
   pin 225 5 290]
theorem band25 : FiniteCuts19227.Band 25 25 2000 2099 :=
  bands (h:=2025) rows25 [15,16,17,18,19,20,21,22,23,40,45,50,55,60,65,70,75,80]
    707 321 [2016,2034,2056,2080,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SplitWindow
