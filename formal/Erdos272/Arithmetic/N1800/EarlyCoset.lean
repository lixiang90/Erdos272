module

public import Erdos272.Certificates.N1800.CosetBands

@[expose] public section
namespace JSP233.CosetWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19 : List Row :=
  [mark 44 1 25,mark 46 1 42,mark 48 1 61,mark 50 1 61,
   mark 52 1 54,mark 54 1 69,mark 56 1 62,mark 58 1 62,
   mark 60 1 70,mark 62 1 89,mark 64 1 65,mark 66 1 64,
   mark 68 1 97,mark 70 1 64,mark 72 1 47,mark 30 2 19,
   mark 32 2 46,mark 34 2 34,mark 36 2 34,mark 38 2 53,
   mark 40 2 38,mark 42 2 49,mark 44 2 36,mark 20 3 28,
   mark 22 3 20,mark 24 3 29,mark 26 3 31,mark 28 3 29,
   mark 30 3 15,pin 225 4 415]
theorem band19 : FiniteCuts19227.Band 19 19 1800 1899 :=
  bands (h:=1900) rows19 [11,13,14,15,16,17,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72]
    503 446 [1831,1867,1899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows20 : List Row :=
  [mark 44 1 33,mark 46 1 42,mark 48 1 61,mark 50 1 61,
   mark 52 1 54,mark 54 1 69,mark 56 1 62,mark 58 1 62,
   mark 60 1 70,mark 62 1 89,mark 64 1 65,mark 66 1 64,
   mark 68 1 97,mark 70 1 64,mark 72 1 54,mark 30 2 17,
   mark 32 2 46,mark 34 2 34,mark 36 2 34,mark 38 2 53,
   mark 40 2 38,mark 42 2 49,mark 44 2 28,mark 20 3 25,
   mark 22 3 20,mark 24 3 29,mark 26 3 31,mark 28 3 29,
   mark 30 3 17,pin 225 4 408]
theorem band20 : FiniteCuts19227.Band 20 20 1800 1899 :=
  bands (h:=1900) rows20 [13,15,16,17,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72]
    509 440 [1827,1858,1891,1899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows21 : List Row :=
  [mark 44 1 1,mark 46 1 42,mark 48 1 61,mark 50 1 61,
   mark 52 1 54,mark 54 1 69,mark 56 1 62,mark 58 1 62,
   mark 60 1 70,mark 62 1 89,mark 64 1 65,mark 66 1 64,
   mark 68 1 97,mark 70 1 64,mark 72 1 71,mark 32 2 45,
   mark 34 2 34,mark 36 2 34,mark 38 2 53,mark 40 2 38,
   mark 42 2 49,mark 44 2 61,mark 22 3 18,mark 24 3 29,
   mark 26 3 31,mark 28 3 29,mark 30 3 33,mark 32 3 2,
   mark 20 4 6,mark 22 4 3,pin 225 4 392]
theorem band21 : FiniteCuts19227.Band 21 21 1800 1899 :=
  bands (h:=1900) rows21 [13,14,15,16,17,19,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72]
    523 424 [1819,1842,1869,1898,1899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.CosetWindow
