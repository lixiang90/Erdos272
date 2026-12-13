module

public import Erdos272.Certificates.N1420.FusionBands
public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.FusionWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17 : List Row :=
  [mark 33 1 10,mark 34 1 15,mark 35 1 28,mark 36 1 6,
   mark 37 1 36,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 13,
   mark 16 2 6,mark 17 2 18,mark 18 2 3,mark 19 2 19,
   mark 20 2 6,mark 21 2 11,mark 22 2 9,mark 23 2 25,
   mark 24 2 4,mark 25 2 20,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 9,mark 16 3 3,pin 225 3 450]
theorem band17 : FiniteCuts19227.Band 17 17 1420 1459 :=
  MinimumWindow.bands (h:=1522) rows17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    13 280 480 [1430,1442,1456,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows18 : List Row :=
  [mark 39 1 13,mark 41 1 48,mark 42 1 1,mark 44 1 18,
   mark 46 1 21,mark 49 1 46,mark 50 1 3,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 64 1 14,mark 26 2 5,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 13,mark 17 3 18,mark 18 3 3,
   mark 19 3 19,mark 20 3 6,mark 21 3 11,mark 22 3 9,
   mark 23 3 25,mark 24 3 4,mark 25 3 20,mark 26 3 7,
   pin 225 4 320,pin 225 5 5]
private def layer18 : List Row :=
  [mark 40 1 12,mark 43 1 43,mark 45 1 21,mark 47 1 53,
   mark 48 1 8,mark 50 1 13,mark 55 1 42,mark 62 1 29,
   mark 63 1 33]
theorem band18 : FiniteCuts19227.Band 18 18 1420 1459 :=
  bands (h:=1520) rows18 layer18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    16 13 13 145 361 [1424,1428,1432,1437,1441,1446,1451,1456,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 37 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36] [37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows19 : List Row :=
  [mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 46 1 21,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 57 1 35,mark 58 1 8,mark 59 1 70,mark 62 1 29,
   mark 27 2 8,mark 28 2 10,mark 29 2 33,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 2,mark 18 3 3,mark 19 3 19,mark 20 3 6,
   mark 21 3 11,mark 22 3 9,mark 23 3 25,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 3 12,pin 225 4 320]
private def layer19 : List Row :=
  [mark 40 1 10,mark 44 1 18,mark 45 1 21,mark 47 1 53,
   mark 56 1 20,mark 58 1 20,mark 61 1 60,mark 63 1 33,
   mark 64 1 19]
theorem band19 : FiniteCuts19227.Band 19 19 1420 1459 :=
  bands (h:=1520) rows19 layer19 [11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    17 14 14 149 357 [1422,1425,1428,1432,1437,1441,1446,1452,1458,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 38 [11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37] [38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.FusionWindow
