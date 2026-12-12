module

public import Erdos272.Certificates.N1800.CosetBands

@[expose] public section
namespace JSP233.CosetWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows28 : List Row :=
  [mark 50 1 48,mark 52 1 54,mark 54 1 69,mark 56 1 62,
   mark 58 1 62,mark 60 1 70,mark 62 1 89,mark 64 1 65,
   mark 66 1 64,mark 68 1 97,mark 70 1 64,mark 72 1 93,
   mark 74 1 39,mark 38 2 8,mark 40 2 38,mark 42 2 49,
   mark 44 2 61,mark 46 2 42,mark 48 2 61,mark 50 2 14,
   mark 32 3 29,mark 34 3 34,mark 36 3 34,mark 38 3 46,
   mark 28 4 12,mark 30 4 33,mark 32 4 18,mark 26 5 2,
   mark 28 5 18,mark 26 6 10,pin 225 5 181]
theorem band28 : FiniteCuts19227.Band 28 28 1800 1899 :=
  bands (h:=1750) rows28 [17,18,19,20,21,22,23,24,25,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    755 204 [1806,1816,1827,1840,1855,1872,1890,1899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows29 : List Row :=
  [mark 50 1 22,mark 52 1 54,mark 54 1 69,mark 56 1 62,
   mark 58 1 62,mark 60 1 70,mark 62 1 89,mark 64 1 65,
   mark 66 1 64,mark 68 1 97,mark 70 1 64,mark 72 1 93,
   mark 74 1 61,mark 40 2 29,mark 42 2 49,mark 44 2 61,
   mark 46 2 42,mark 48 2 61,mark 50 2 39,mark 34 3 30,
   mark 36 3 34,mark 38 3 53,mark 40 3 10,mark 30 4 33,
   mark 32 4 46,mark 34 4 5,mark 28 5 7,mark 28 6 14,
   mark 28 7 6,pin 225 5 158]
theorem band29 : FiniteCuts19227.Band 29 29 1800 1899 :=
  bands (h:=1750) rows29 [17,18,19,20,21,22,23,24,25,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    808 178 [1820,1845,1872,1899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 50 1 6,mark 52 1 54,mark 54 1 69,mark 56 1 62,
   mark 58 1 62,mark 60 1 70,mark 62 1 89,mark 64 1 65,
   mark 66 1 64,mark 68 1 97,mark 70 1 64,mark 72 1 93,
   mark 74 1 81,mark 40 2 5,mark 42 2 49,mark 44 2 61,
   mark 46 2 42,mark 48 2 61,mark 50 2 56,mark 34 3 15,
   mark 36 3 34,mark 38 3 53,mark 40 3 34,mark 30 4 2,
   mark 32 4 46,mark 34 4 20,mark 30 5 32,mark 28 6 1,
   mark 28 7 10,pin 225 5 139]
theorem band30 : FiniteCuts19227.Band 30 30 1800 1899 :=
  bands (h:=1750) rows30 [17,18,19,20,21,22,23,24,25,26,27,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    849 157 [1832,1875,1899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows31 : List Row :=
  [mark 52 1 41,mark 54 1 69,mark 56 1 62,mark 58 1 62,
   mark 60 1 70,mark 62 1 89,mark 64 1 65,mark 66 1 64,
   mark 68 1 97,mark 70 1 64,mark 72 1 93,mark 74 1 100,
   mark 42 2 44,mark 44 2 61,mark 46 2 42,mark 48 2 61,
   mark 50 2 61,mark 52 2 14,mark 36 3 31,mark 38 3 53,
   mark 40 3 38,mark 42 3 6,mark 32 4 39,mark 34 4 34,
   mark 36 4 4,mark 30 5 11,mark 32 5 8,mark 30 6 19,
   mark 30 8 3,pin 225 5 120]
theorem band31 : FiniteCuts19227.Band 31 31 1800 1899 :=
  bands (h:=1750) rows31 [18,19,21,22,23,24,25,26,27,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    903 136 [1854,1899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.CosetWindow
