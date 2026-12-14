module

public import Erdos272.Counting.N724.FlankLong

@[expose] public section
namespace JSP233.FlankWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

private def rows30 : List Row :=
  [mark 36 1 2,mark 37 1 36,mark 38 1 17,mark 39 1 26,
   mark 40 1 12,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 3,mark 31 2 21,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 4,mark 29 3 33,mark 31 3 10]
theorem band30 : FiniteCuts19227.Band 30 39 724 735 :=
  TransferWindow.flatBands (h:=730) rows30 [19,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50]
    [729,735]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows40 : List Row :=
  [mark 39 1 26,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 3]
theorem band40 : FiniteCuts19227.Band 40 48 724 735 :=
  TransferWindow.flatBands (h:=730) rows40 [31,37,38,39,40,41,42,43,44,45,46,47,48,49,50]
    [730,735]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.FlankWindow
