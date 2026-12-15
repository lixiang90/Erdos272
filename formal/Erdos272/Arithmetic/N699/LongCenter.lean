module

public import Erdos272.Counting.N699.CenterLong

@[expose] public section
namespace JSP233.CenterWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

private def rows30 : List Row :=
  [mark 35 1 2,mark 36 1 6,mark 37 1 36,mark 38 1 17,
   mark 39 1 26,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 37,mark 31 2 25,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 26,
   mark 29 3 33,mark 31 3 6]
theorem band30 : FiniteCuts19227.Band 30 39 699 703 :=
  TransferWindow.flatBands (h:=718) rows30 [20,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49]
    [699,700,701,702,703]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows40 : List Row :=
  [mark 39 1 26,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 37]
theorem band40 : FiniteCuts19227.Band 40 48 699 703 :=
  TransferWindow.flatBands (h:=718) rows40 [31,37,38,39,40,41,42,43,44,45,46,47,48,49]
    [699,700,701,702,703]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.CenterWindow
