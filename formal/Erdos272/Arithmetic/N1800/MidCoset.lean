module

public import Erdos272.Certificates.N1800.CosetBands

@[expose] public section
namespace JSP233.CosetWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22 : List Row :=
  [mark 48 1 36,mark 50 1 61,mark 52 1 54,mark 54 1 69,
   mark 56 1 62,mark 58 1 62,mark 60 1 70,mark 62 1 89,
   mark 64 1 65,mark 66 1 64,mark 68 1 97,mark 70 1 64,
   mark 72 1 93,mark 74 1 64,mark 36 2 30,mark 38 2 53,
   mark 40 2 38,mark 42 2 49,mark 44 2 61,mark 46 2 42,
   mark 48 2 25,mark 26 3 9,mark 28 3 29,mark 30 3 33,
   mark 32 3 46,mark 34 3 34,mark 36 3 5,mark 20 4 6,
   mark 22 4 20,mark 24 4 29,mark 26 4 22,pin 225 5 305]
theorem band22 : FiniteCuts19227.Band 22 22 1800 1899 :=
  bands (h:=1900) rows22 [13,15,16,17,18,19,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    609 340 [1814,1830,1848,1869,1893,1899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows23 : List Row :=
  [mark 48 1 21,mark 50 1 61,mark 52 1 54,mark 54 1 69,
   mark 56 1 62,mark 58 1 62,mark 60 1 70,mark 62 1 89,
   mark 64 1 65,mark 66 1 64,mark 68 1 97,mark 70 1 64,
   mark 72 1 93,mark 74 1 79,mark 36 2 28,mark 38 2 53,
   mark 40 2 38,mark 42 2 49,mark 44 2 61,mark 46 2 42,
   mark 48 2 40,mark 28 3 20,mark 30 3 33,mark 32 3 46,
   mark 34 3 34,mark 36 3 7,mark 22 4 20,mark 24 4 29,
   mark 26 4 31,mark 28 4 9,pin 225 5 290]
theorem band23 : FiniteCuts19227.Band 23 23 1800 1899 :=
  bands (h:=1900) rows23 [13,14,15,16,17,18,19,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    625 324 [1812,1826,1843,1862,1884,1899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows24 : List Row :=
  [mark 48 1 6,mark 50 1 61,mark 52 1 54,mark 54 1 69,
   mark 56 1 62,mark 58 1 62,mark 60 1 70,mark 62 1 89,
   mark 64 1 65,mark 66 1 64,mark 68 1 97,mark 70 1 64,
   mark 72 1 93,mark 74 1 94,mark 36 2 8,mark 38 2 53,
   mark 40 2 38,mark 42 2 49,mark 44 2 61,mark 46 2 42,
   mark 48 2 55,mark 28 3 13,mark 30 3 33,mark 32 3 46,
   mark 34 3 34,mark 36 3 27,mark 24 4 29,mark 26 4 31,
   mark 28 4 16,mark 22 5 9,pin 225 5 275]
theorem band24 : FiniteCuts19227.Band 24 24 1800 1899 :=
  bands (h:=1900) rows24 [14,15,16,17,18,19,20,21,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    650 308 [1807,1818,1830,1845,1862,1881,1899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.CosetWindow
