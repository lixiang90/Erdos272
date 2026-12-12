module

public import Erdos272.Certificates.N1900.PairedBands

@[expose] public section
namespace JSP233.PairedWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25 : List Row :=
  [mark 50 1 38,mark 52 1 54,mark 54 1 69,mark 56 1 62,
   mark 58 1 62,mark 60 1 70,mark 62 1 89,mark 64 1 65,
   mark 66 1 64,mark 68 1 97,mark 70 1 64,mark 72 1 93,
   mark 74 1 89,mark 38 2 31,mark 40 2 38,mark 42 2 49,
   mark 44 2 61,mark 46 2 42,mark 48 2 61,mark 50 2 24,
   mark 30 3 9,mark 32 3 46,mark 34 3 34,mark 36 3 34,
   mark 38 3 23,mark 26 4 35,mark 28 4 29,mark 30 4 25,
   mark 26 5 1,pin 225 5 261]
theorem band25 : FiniteCuts19227.Band 25 25 1900 1999 :=
  bands (h:=1880) rows25 [15,16,17,18,19,20,21,22,23,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    669 291 [1904,1910,1917,1925,1934,1944,1955,1968,1980,1995,1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows26 : List Row :=
  [mark 50 1 40,mark 52 1 54,mark 54 1 69,mark 56 1 62,
   mark 58 1 62,mark 60 1 70,mark 62 1 89,mark 64 1 65,
   mark 66 1 64,mark 68 1 97,mark 70 1 64,mark 72 1 93,
   mark 74 1 107,mark 38 2 17,mark 40 2 38,mark 42 2 49,
   mark 44 2 61,mark 46 2 42,mark 48 2 61,mark 50 2 21,
   mark 32 3 43,mark 34 3 34,mark 36 3 34,mark 38 3 37,
   mark 26 4 18,mark 28 4 29,mark 30 4 33,mark 32 4 3,
   mark 26 5 13,pin 225 5 242]
theorem band26 : FiniteCuts19227.Band 26 26 1900 1999 :=
  bands (h:=1880) rows26 [15,16,17,18,19,20,21,22,23,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    713 270 [1905,1912,1920,1930,1941,1954,1969,1985,1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows27 : List Row :=
  [mark 50 1 15,mark 52 1 54,mark 54 1 69,mark 56 1 62,
   mark 58 1 62,mark 60 1 70,mark 62 1 89,mark 64 1 65,
   mark 66 1 64,mark 68 1 97,mark 70 1 64,mark 72 1 93,
   mark 74 1 107,mark 76 1 16,mark 38 2 13,mark 40 2 38,
   mark 42 2 49,mark 44 2 61,mark 46 2 42,mark 48 2 61,
   mark 50 2 46,mark 32 3 23,mark 34 3 34,mark 36 3 34,
   mark 38 3 41,mark 28 4 29,mark 30 4 33,mark 32 4 23,
   mark 26 5 14,mark 26 6 4,pin 225 5 226]
theorem band27 : FiniteCuts19227.Band 27 27 1900 1999 :=
  bands (h:=1880) rows27 [16,17,18,19,20,21,22,23,24,25,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76]
    747 253 [1902,1906,1911,1917,1924,1932,1941,1952,1968,1984,1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.PairedWindow
