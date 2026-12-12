module

public import Erdos272.Certificates.N1700.FocalBands

@[expose] public section
namespace JSP233.FocalWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22 : List Row :=
  [mark 48 1 54,mark 50 1 61,mark 52 1 54,mark 54 1 69,
   mark 56 1 62,mark 58 1 62,mark 60 1 70,mark 62 1 89,
   mark 64 1 65,mark 66 1 64,mark 68 1 97,mark 70 1 64,
   mark 72 1 93,mark 34 2 1,mark 36 2 34,mark 38 2 53,
   mark 40 2 38,mark 42 2 49,mark 44 2 61,mark 46 2 42,
   mark 48 2 7,mark 26 3 7,mark 28 3 29,mark 30 3 33,
   mark 32 3 46,mark 34 3 34,mark 22 4 20,mark 24 4 29,
   mark 26 4 24,pin 225 5 289]
theorem band22 : FiniteCuts19227.Band 22 22 1700 1799 :=
  bands (h:=1820) rows22 [13,15,16,17,18,19,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72]
    584 325 [1727,1759,1795,1799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows23 : List Row :=
  [mark 48 1 34,mark 50 1 61,mark 52 1 54,mark 54 1 69,
   mark 56 1 62,mark 58 1 62,mark 60 1 70,mark 62 1 89,
   mark 64 1 65,mark 66 1 64,mark 68 1 97,mark 70 1 64,
   mark 72 1 93,mark 74 1 15,mark 36 2 28,mark 38 2 53,
   mark 40 2 38,mark 42 2 49,mark 44 2 61,mark 46 2 42,
   mark 48 2 27,mark 28 3 13,mark 30 3 33,mark 32 3 46,
   mark 34 3 34,mark 36 3 7,mark 22 4 9,mark 24 4 29,
   mark 26 4 31,mark 28 4 16,pin 225 5 274]
theorem band23 : FiniteCuts19227.Band 23 23 1700 1799 :=
  bands (h:=1820) rows23 [13,14,15,16,17,18,19,20,21,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    600 309 [1722,1750,1782,1799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows24 : List Row :=
  [mark 48 1 21,mark 50 1 61,mark 52 1 54,mark 54 1 69,
   mark 56 1 62,mark 58 1 62,mark 60 1 70,mark 62 1 89,
   mark 64 1 65,mark 66 1 64,mark 68 1 97,mark 70 1 64,
   mark 72 1 93,mark 74 1 30,mark 36 2 10,mark 38 2 53,
   mark 40 2 38,mark 42 2 49,mark 44 2 61,mark 46 2 42,
   mark 48 2 40,mark 28 3 8,mark 30 3 33,mark 32 3 46,
   mark 34 3 34,mark 36 3 25,mark 24 4 20,mark 26 4 31,
   mark 28 4 21,mark 24 5 9,pin 225 5 259]
theorem band24 : FiniteCuts19227.Band 24 24 1700 1799 :=
  bands (h:=1820) rows24 [14,15,16,17,18,19,20,21,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    627 293 [1716,1736,1760,1791,1799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FocalWindow
