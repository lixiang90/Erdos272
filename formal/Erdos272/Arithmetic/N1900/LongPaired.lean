module

public import Erdos272.Certificates.N1900.PairedBands

@[expose] public section
namespace JSP233.PairedWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows32 : List Row :=
  [mark 54 1 48,mark 56 1 62,mark 58 1 62,mark 60 1 70,
   mark 62 1 89,mark 64 1 65,mark 66 1 64,mark 68 1 97,
   mark 70 1 64,mark 72 1 93,mark 74 1 107,mark 76 1 70,
   mark 78 1 50,mark 44 2 41,mark 46 2 42,mark 48 2 61,
   mark 50 2 61,mark 52 2 54,mark 54 2 22,mark 38 3 40,
   mark 40 3 38,mark 42 3 49,mark 44 3 21,mark 34 4 28,
   mark 36 4 34,mark 38 4 14,mark 32 5 25,mark 34 5 7,
   mark 32 6 11,mark 32 7 12,pin 225 5 123]
theorem band32 : FiniteCuts19227.Band 32 33 1900 1999 :=
  bands (h:=1880) rows32 [19,21,22,23,24,25,26,27,28,29,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78]
    992 138 [1940,1992,1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows34 : List Row :=
  [mark 56 1 53,mark 58 1 62,mark 60 1 70,mark 62 1 89,
   mark 64 1 65,mark 66 1 64,mark 68 1 97,mark 70 1 64,
   mark 72 1 93,mark 74 1 107,mark 76 1 70,mark 78 1 80,
   mark 80 1 27,mark 46 2 30,mark 48 2 61,mark 50 2 61,
   mark 52 2 54,mark 54 2 69,mark 56 2 10,mark 40 3 34,
   mark 42 3 49,mark 44 3 61,mark 46 3 13,mark 36 4 4,
   mark 38 4 53,mark 40 4 5,mark 34 5 12,mark 36 5 31,
   mark 34 6 18,mark 32 7 13,mark 34 7 5,mark 32 8 2,
   mark 32 9 3,pin 225 5 66]
theorem band34 : FiniteCuts19227.Band 34 36 1900 1999 :=
  bands (h:=1880) rows34 [19,20,21,22,23,24,25,26,27,28,29,31,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80]
    1204 74 [1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List Row :=
  [mark 58 1 54,mark 60 1 70,mark 62 1 89,mark 64 1 65,
   mark 66 1 64,mark 68 1 97,mark 70 1 64,mark 72 1 93,
   mark 74 1 107,mark 76 1 70,mark 78 1 80,mark 80 1 88,
   mark 48 2 44,mark 50 2 61,mark 52 2 54,mark 54 2 69,
   mark 56 2 62,mark 58 2 9,mark 42 3 18,mark 44 3 61,
   mark 46 3 42,mark 48 3 18,mark 38 4 9,mark 40 4 38,
   mark 42 4 32,mark 38 5 32,mark 36 6 32,mark 38 6 13,
   mark 36 7 1,mark 36 8 3,pin 225 5 5]
theorem band37 : FiniteCuts19227.Band 37 44 1900 1999 :=
  bands (h:=1880) rows37 [22,23,25,27,28,29,31,32,33,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80]
    1720 5 [1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [mark 58 1 6,mark 60 1 70,mark 62 1 89,mark 64 1 65,
   mark 66 1 64,mark 68 1 97,mark 70 1 64,mark 72 1 93,
   mark 74 1 107,mark 76 1 70,mark 78 1 80,mark 80 1 92,
   mark 48 2 11,mark 50 2 61,mark 52 2 54,mark 54 2 69,
   mark 56 2 62,mark 58 2 56,mark 44 3 16,mark 46 3 42,
   mark 48 3 51,mark 44 4 2]
theorem band45 : FiniteCuts19227.Band 45 113 1900 1999 :=
  bands (h:=1880) rows45 [32,38,40,41,43,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80]
    1880 0 [1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.PairedWindow
