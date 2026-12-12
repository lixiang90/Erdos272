module

public import Erdos272.Certificates.N1700.FocalBands

@[expose] public section
namespace JSP233.FocalWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows32 : List Row :=
  [mark 52 1 11,mark 54 1 69,mark 56 1 62,mark 58 1 62,
   mark 60 1 70,mark 62 1 89,mark 64 1 65,mark 66 1 64,
   mark 68 1 97,mark 70 1 64,mark 72 1 93,mark 74 1 107,
   mark 76 1 23,mark 44 2 51,mark 46 2 42,mark 48 2 61,
   mark 50 2 61,mark 52 2 44,mark 38 3 39,mark 40 3 38,
   mark 42 3 49,mark 44 3 11,mark 34 4 21,mark 36 4 34,
   mark 38 4 15,mark 32 5 19,mark 34 5 14,mark 32 6 12,
   mark 32 7 13,mark 32 9 4,pin 225 5 90]
theorem band32 : FiniteCuts19227.Band 32 33 1700 1799 :=
  bands (h:=1750) rows32 [19,20,21,22,23,24,25,26,27,28,29,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76]
    999 103 [1768,1799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows34 : List Row :=
  [mark 54 1 30,mark 56 1 62,mark 58 1 62,mark 60 1 70,
   mark 62 1 89,mark 64 1 65,mark 66 1 64,mark 68 1 97,
   mark 70 1 64,mark 72 1 93,mark 74 1 107,mark 76 1 70,
   mark 78 1 3,mark 44 2 5,mark 46 2 42,mark 48 2 61,
   mark 50 2 61,mark 52 2 54,mark 54 2 40,mark 38 3 3,
   mark 40 3 38,mark 42 3 49,mark 44 3 57,mark 36 4 4,
   mark 38 4 51,mark 34 5 12,mark 36 5 31,mark 34 6 18,
   mark 32 7 13,mark 34 7 5,mark 32 8 2,mark 32 9 3,
   pin 225 5 40]
theorem band34 : FiniteCuts19227.Band 34 36 1700 1799 :=
  bands (h:=1750) rows34 [19,20,21,22,23,24,25,26,27,28,29,31,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78]
    1224 45 [1799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List Row :=
  [mark 56 1 24,mark 58 1 62,mark 60 1 70,mark 62 1 89,
   mark 64 1 65,mark 66 1 64,mark 68 1 97,mark 70 1 64,
   mark 72 1 93,mark 74 1 107,mark 76 1 70,mark 78 1 42,
   mark 48 2 55,mark 50 2 61,mark 52 2 54,mark 54 2 69,
   mark 56 2 38,mark 42 3 18,mark 44 3 61,mark 46 3 42,
   mark 48 3 7,mark 38 4 2,mark 40 4 38,mark 42 4 32,
   mark 38 5 29,mark 36 6 6,mark 38 6 23]
theorem band37 : FiniteCuts19227.Band 37 44 1700 1799 :=
  bands (h:=1750) rows37 [23,26,28,29,31,32,33,34,35,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78]
    1749 0 [1799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [mark 58 1 36,mark 60 1 70,mark 62 1 89,mark 64 1 65,
   mark 66 1 64,mark 68 1 97,mark 70 1 64,mark 72 1 93,
   mark 74 1 107,mark 76 1 70,mark 78 1 80,mark 80 1 32,
   mark 48 2 31,mark 50 2 61,mark 52 2 54,mark 54 2 69,
   mark 56 2 62,mark 58 2 26,mark 44 3 18,mark 46 3 42,
   mark 48 3 31]
theorem band45 : FiniteCuts19227.Band 45 113 1700 1799 :=
  bands (h:=1820) rows45 [32,39,41,43,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80]
    1820 0 [1736,1798,1799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FocalWindow
