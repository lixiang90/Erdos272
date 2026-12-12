module

public import Erdos272.Certificates.N2000.SplitBands

@[expose] public section
namespace JSP233.SplitWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows14 : List Row :=
  [mark 40 1 425,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 147,pin 225 2 972]
theorem band14 : FiniteCuts19227.Band 14 16 2000 2099 :=
  bands (h:=2025) rows14 [9,11,12,40,45,50,55,60]
    45 967 [2053,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows17 : List Row :=
  [mark 40 1 69,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 213,mark 70 1 133,mark 40 2 333,
   pin 225 3 620]
theorem band17 : FiniteCuts19227.Band 17 17 2000 2099 :=
  bands (h:=2025) rows17 [11,12,13,14,15,40,45,50,55,60,65,70]
    375 637 [2073,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows18 : List Row :=
  [mark 40 1 63,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 213,mark 70 1 138,mark 40 2 331,
   pin 225 3 615]
theorem band18 : FiniteCuts19227.Band 18 18 2000 2099 :=
  bands (h:=2025) rows18 [11,13,14,15,16,40,45,50,55,60,65,70]
    378 634 [2065,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SplitWindow
