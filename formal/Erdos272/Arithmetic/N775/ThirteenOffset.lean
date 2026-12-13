module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows13to13 : List Row :=
  [mark 12 3 2,mark 13 3 12,mark 14 3 5,mark 15 3 7,
   mark 16 3 8,mark 17 3 18,mark 18 3 3,mark 19 2 19,
   mark 20 2 6,mark 21 2 11,mark 22 2 9,mark 23 2 25,
   mark 24 2 4,mark 25 2 20,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 66 1 5,mark 67 1 67,mark 68 1 30,mark 69 1 36,
   pin 225 5 592]
private def layer13to13 : List Row :=
  []
private theorem part13to13 : Slice ChainPanel.latest 13 13 8 775 799 :=
  slices ChainPanel.latest (h:=2021) (ρ:=19) rows13to13 layer13to13 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69]
    12 8 [1010,1347,1408,1412] [12,13] [777,780,783,786,790,794,798,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 49 [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 786 [777,780,783,786] [790,794,798,799] (by apply splitCrowded 780 [777,780] [783,786] <;> decide +kernel) (by apply splitCrowded 794 [790,794] [798,799] <;> decide +kernel))

private def rows13to14 : List Row :=
  [mark 13 3 13,mark 14 3 6,mark 15 3 7,mark 16 3 8,
   mark 17 3 18,mark 18 3 3,mark 19 3 19,mark 20 3 6,
   mark 21 3 11,mark 22 3 9,mark 23 3 3,mark 24 2 4,
   mark 26 2 11,mark 27 2 19,mark 29 2 33,mark 31 2 30,
   mark 34 2 15,mark 36 2 6,mark 37 2 28,mark 41 1 31,
   mark 41 2 2,mark 49 1 46,mark 56 1 20,mark 57 1 35,
   mark 61 1 60,mark 66 1 5,mark 67 1 67,mark 70 1 11,
   mark 71 1 12,pin 225 5 541]
private def layer13to14 : List Row :=
  [mark 23 2 22,mark 25 2 20,mark 28 2 10,mark 32 2 16,
   mark 33 2 19,mark 35 2 28,mark 37 2 8,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 1 15,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 58 1 27,mark 59 1 70,mark 62 1 29,mark 63 1 33,
   mark 64 1 32,mark 65 1 59,mark 68 1 30,mark 69 1 53]
private theorem part13to14 : Slice ChainPanel.latest 13 14 12 775 799 :=
  slices ChainPanel.latest (h:=2021) (ρ:=30) rows13to14 layer13to14 [10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71]
    13 12 [317] [12,13] [777,780,784,788,792,797,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71] (by decide +kernel) (by apply splitCells 51 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 784 [777,780,784] [788,792,797,799] (by apply splitCrowded 777 [777] [780,784] <;> decide +kernel) (by apply splitCrowded 792 [788,792] [797,799] <;> decide +kernel))

theorem band13 : FiniteCuts19227.Band 13 13 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part13to13 part13to14

end JSP233.OffsetWindow
