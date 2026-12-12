module

public import Erdos272.Certificates.N1700.FocalBands

@[expose] public section
namespace JSP233.FocalWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows13 : List Row :=
  [mark 20 1 80,mark 22 1 20,mark 24 1 29,mark 26 1 31,
   mark 28 1 29,mark 30 1 33,mark 32 1 46,mark 34 1 34,
   mark 36 1 34,mark 38 1 53,mark 40 1 38,mark 42 1 49,
   mark 44 1 61,mark 46 1 42,mark 48 1 61,mark 50 1 61,
   mark 52 1 54,mark 54 1 69,mark 56 1 62,mark 58 1 13,
   pin 225 2 880]
theorem band13 : FiniteCuts19227.Band 13 15 1700 1799 :=
  bands (h:=1820) rows13 [9,10,11,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58]
    30 880 [1741,1785,1799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows16 : List Row :=
  [mark 36 1 26,mark 38 1 53,mark 40 1 38,mark 42 1 49,
   mark 44 1 61,mark 46 1 42,mark 48 1 61,mark 50 1 61,
   mark 52 1 54,mark 54 1 69,mark 56 1 62,mark 58 1 62,
   mark 60 1 70,mark 62 1 89,mark 64 1 65,mark 66 1 44,
   mark 20 2 61,mark 22 2 20,mark 24 2 29,mark 26 2 31,
   mark 28 2 29,mark 30 2 33,mark 32 2 46,mark 34 2 34,
   mark 36 2 9,pin 225 3 564]
theorem band16 : FiniteCuts19227.Band 16 17 1700 1799 :=
  bands (h:=1820) rows16 [10,11,12,13,14,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66]
    321 588 [1736,1775,1799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows18 : List Row :=
  [mark 44 1 60,mark 46 1 42,mark 48 1 61,mark 50 1 61,
   mark 52 1 54,mark 54 1 69,mark 56 1 62,mark 58 1 62,
   mark 60 1 70,mark 62 1 89,mark 64 1 65,mark 66 1 64,
   mark 68 1 97,mark 70 1 46,mark 28 2 9,mark 30 2 33,
   mark 32 2 46,mark 34 2 34,mark 36 2 34,mark 38 2 53,
   mark 40 2 38,mark 42 2 49,mark 44 2 1,mark 20 3 46,
   mark 22 3 20,mark 24 3 29,mark 26 3 31,mark 28 3 21,
   pin 225 4 395,pin 225 5 5]
theorem band18 : FiniteCuts19227.Band 18 18 1700 1799 :=
  bands (h:=1820) rows18 [11,12,13,14,15,16,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70]
    477 432 [1743,1791,1799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FocalWindow
