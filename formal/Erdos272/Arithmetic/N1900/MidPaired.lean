module

public import Erdos272.Certificates.N1900.PairedBands

@[expose] public section
namespace JSP233.PairedWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22 : List Row :=
  [mark 46 1 33,mark 48 1 61,mark 50 1 61,mark 52 1 54,
   mark 54 1 69,mark 56 1 62,mark 58 1 62,mark 60 1 70,
   mark 62 1 89,mark 64 1 65,mark 66 1 64,mark 68 1 97,
   mark 70 1 64,mark 72 1 93,mark 74 1 26,mark 32 2 28,
   mark 34 2 34,mark 36 2 34,mark 38 2 53,mark 40 2 38,
   mark 42 2 49,mark 44 2 61,mark 46 2 10,mark 26 3 80,
   mark 28 3 29,mark 30 3 33,mark 32 3 19,mark 26 4 1,
   pin 225 4 394]
theorem band22 : FiniteCuts19227.Band 22 22 1900 1999 :=
  bands (h:=1950) rows22 [13,15,16,17,18,19,20,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    547 425 [1916,1936,1958,1982,1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows23 : List Row :=
  [mark 50 1 56,mark 52 1 54,mark 54 1 69,mark 56 1 62,
   mark 58 1 62,mark 60 1 70,mark 62 1 89,mark 64 1 65,
   mark 66 1 64,mark 68 1 97,mark 70 1 64,mark 72 1 93,
   mark 74 1 107,mark 76 1 12,mark 36 2 10,mark 38 2 53,
   mark 40 2 38,mark 42 2 49,mark 44 2 61,mark 46 2 42,
   mark 48 2 61,mark 50 2 5,mark 28 3 7,mark 30 3 33,
   mark 32 3 46,mark 34 3 34,mark 36 3 24,mark 26 4 69,
   mark 28 4 23,pin 225 5 300]
theorem band23 : FiniteCuts19227.Band 23 23 1900 1999 :=
  bands (h:=1950) rows23 [13,14,15,16,17,18,19,20,21,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76]
    641 333 [1913,1928,1945,1968,1992,1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows24 : List Row :=
  [mark 50 1 52,mark 52 1 54,mark 54 1 69,mark 56 1 62,
   mark 58 1 62,mark 60 1 70,mark 62 1 89,mark 64 1 65,
   mark 66 1 64,mark 68 1 97,mark 70 1 64,mark 72 1 93,
   mark 74 1 107,mark 76 1 18,mark 36 2 1,mark 38 2 53,
   mark 40 2 38,mark 42 2 49,mark 44 2 61,mark 46 2 42,
   mark 48 2 61,mark 50 2 9,mark 28 3 11,mark 30 3 33,
   mark 32 3 46,mark 34 3 34,mark 36 3 33,mark 26 4 60,
   mark 28 4 19,pin 225 5 294]
theorem band24 : FiniteCuts19227.Band 24 24 1900 1999 :=
  bands (h:=1950) rows24 [15,16,17,18,19,20,21,22,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76]
    647 327 [1911,1924,1939,1957,1977,1999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.PairedWindow
