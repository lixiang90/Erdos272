module

public import Erdos272.Certificates.N2000.SplitBands

@[expose] public section
namespace JSP233.SplitWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19 : List Row :=
  [mark 40 1 33,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 213,mark 70 1 158,mark 40 2 330,
   mark 40 3 13,pin 225 3 595]
theorem band19 : FiniteCuts19227.Band 19 20 2000 2099 :=
  bands (h:=2025) rows19 [11,13,14,15,16,17,40,45,50,55,60,65,70]
    395 617 [2012,2026,2041,2058,2076,2096,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows21 : List Row :=
  [mark 50 1 142,mark 55 1 165,mark 60 1 152,mark 65 1 213,
   mark 70 1 166,mark 75 1 156,mark 40 2 203,mark 45 2 131,
   mark 50 2 2,mark 40 3 151,pin 225 4 432]
theorem band21 : FiniteCuts19227.Band 21 21 2000 2099 :=
  bands (h:=2025) rows21 [13,15,16,17,18,19,40,45,50,55,60,65,70,75]
    548 462 [2034,2072,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows22 : List Row :=
  [mark 50 1 137,mark 55 1 165,mark 60 1 152,mark 65 1 213,
   mark 70 1 166,mark 75 1 174,mark 40 2 182,mark 45 2 131,
   mark 50 2 7,mark 40 3 166,pin 225 4 414]
theorem band22 : FiniteCuts19227.Band 22 22 2000 2099 :=
  bands (h:=2025) rows22 [13,15,16,17,18,19,20,40,45,50,55,60,65,70,75]
    566 444 [2025,2054,2087,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SplitWindow
