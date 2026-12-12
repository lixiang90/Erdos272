module

public import Erdos272.Certificates.N1900.PairedBands

@[expose] public section
namespace JSP233.PairedWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows28 : List Row :=
  [mark 50 1 9,mark 52 1 54,mark 54 1 69,mark 56 1 62,
   mark 58 1 62,mark 60 1 70,mark 62 1 89,mark 64 1 65,
   mark 66 1 64,mark 68 1 97,mark 70 1 64,mark 72 1 93,
   mark 74 1 107,mark 76 1 36,mark 40 2 28,mark 42 2 49,
   mark 44 2 61,mark 46 2 42,mark 48 2 61,mark 50 2 53,
   mark 32 3 22,mark 34 3 34,mark 36 3 34,mark 38 3 53,
   mark 40 3 11,mark 28 4 12,mark 30 4 33,mark 32 4 25,
   mark 26 5 2,mark 28 5 18,mark 26 6 10,pin 225 5 207]
theorem band28 : FiniteCuts19227.Band 28 28 1900 1999 :=
  bands (h:=1880) rows28 [17,18,19,20,21,22,23,25,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76]
    785 232 [1904,1910,1918,1926,1936,1948,1962,1979,1998,1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows29 : List Row :=
  [mark 52 1 30,mark 54 1 69,mark 56 1 62,mark 58 1 62,
   mark 60 1 70,mark 62 1 89,mark 64 1 65,mark 66 1 64,
   mark 68 1 97,mark 70 1 64,mark 72 1 93,mark 74 1 107,
   mark 76 1 58,mark 40 2 5,mark 42 2 49,mark 44 2 61,
   mark 46 2 42,mark 48 2 61,mark 50 2 61,mark 52 2 24,
   mark 34 3 16,mark 36 3 34,mark 38 3 53,mark 40 3 34,
   mark 30 4 26,mark 32 4 46,mark 34 4 18,mark 30 5 7,
   mark 28 6 14,mark 28 7 6,pin 225 5 184]
theorem band29 : FiniteCuts19227.Band 29 29 1900 1999 :=
  bands (h:=1880) rows29 [17,18,19,20,21,22,23,24,25,26,27,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76]
    840 206 [1912,1927,1945,1968,1995,1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 52 1 21,mark 54 1 69,mark 56 1 62,mark 58 1 62,
   mark 60 1 70,mark 62 1 89,mark 64 1 65,mark 66 1 64,
   mark 68 1 97,mark 70 1 64,mark 72 1 93,mark 74 1 107,
   mark 76 1 70,mark 78 1 8,mark 42 2 37,mark 44 2 61,
   mark 46 2 42,mark 48 2 61,mark 50 2 61,mark 52 2 34,
   mark 34 3 8,mark 36 3 34,mark 38 3 53,mark 40 3 38,
   mark 42 3 13,mark 30 4 2,mark 32 4 46,mark 34 4 27,
   mark 30 5 32,mark 28 6 1,mark 28 7 10,pin 225 5 165]
theorem band30 : FiniteCuts19227.Band 30 30 1900 1999 :=
  bands (h:=1880) rows30 [17,18,19,20,21,22,23,24,25,26,27,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78]
    880 185 [1924,1955,1992,1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows31 : List Row :=
  [mark 54 1 60,mark 56 1 62,mark 58 1 62,mark 60 1 70,
   mark 62 1 89,mark 64 1 65,mark 66 1 64,mark 68 1 97,
   mark 70 1 64,mark 72 1 93,mark 74 1 107,mark 76 1 70,
   mark 78 1 27,mark 42 2 15,mark 44 2 61,mark 46 2 42,
   mark 48 2 61,mark 50 2 61,mark 52 2 54,mark 54 2 10,
   mark 36 3 13,mark 38 3 53,mark 40 3 38,mark 42 3 35,
   mark 32 4 28,mark 34 4 34,mark 36 4 22,mark 32 5 19,
   mark 30 6 19,mark 30 8 3,pin 225 5 146]
theorem band31 : FiniteCuts19227.Band 31 31 1900 1999 :=
  bands (h:=1880) rows31 [18,19,21,22,23,24,25,26,27,28,29,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78]
    922 164 [1940,1992,1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.PairedWindow
