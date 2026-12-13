module

public import Erdos272.Certificates.N900.ReachBands

@[expose] public section
namespace JSP233.ReachWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows16to16 : List Row :=
  [mark 39 1 26,mark 41 1 48,mark 42 1 1,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 36,mark 48 1 8,
   mark 49 1 46,mark 51 1 32,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 61 1 60,mark 62 1 29,mark 25 2 13,
   mark 26 2 11,mark 27 2 19,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 14 3 5,
   mark 15 3 7,mark 16 3 8,mark 17 3 18,mark 18 3 3,
   mark 19 3 19,mark 20 3 6,mark 21 3 11,mark 22 3 9,
   mark 23 3 25,mark 24 3 4,mark 25 3 7,pin 225 4 317,
   pin 225 5 14]
private def layer16to16 : List Row :=
  [mark 38 1 17,mark 40 1 12,mark 43 1 43,mark 47 1 18,
   mark 50 1 15,mark 52 1 22,mark 63 1 8]
private theorem part16to16 : Slice ReachPanel.latest 16 16 11 900 949 :=
  slices ReachPanel.latest (h:=1487) rows16to16 layer16to16 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    15 11 [608,991,1115,1126] [12,16] [903,907,912,917,923,929,936,943,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] (by decide +kernel) (by apply splitCells 47 [29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 917 [903,907,912,917] [923,929,936,943,949] (by apply splitCrowded 907 [903,907] [912,917] <;> decide +kernel) (by exact splitCrowded 929 [923,929] [936,943,949] (by decide +kernel) (by apply splitCrowded 936 [936] [943,949] <;> decide +kernel)))

private def rows16to17 : List Row :=
  [mark 48 1 8,mark 53 1 28,mark 26 2 11,mark 33 2 2,
   mark 15 4 7,pin 225 4 292,pin 225 5 20]
private def layer16to17 : List Row :=
  [mark 37 1 2,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 32,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 15,
   mark 25 2 14,mark 27 2 19,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 17,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 35,mark 16 3 8,
   mark 17 3 18,mark 18 3 3,mark 19 3 19,mark 20 3 6,
   mark 21 3 11,mark 22 3 9,mark 23 3 25,mark 24 3 4,
   mark 25 3 6]
private theorem part16to17 : Slice ReachPanel.latest 16 17 15 900 949 :=
  slices ReachPanel.latest (h:=1446) rows16to17 layer16to17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62]
    16 15 [35] [14,16] [901,903,906,909,912,915,919,923,927,932,937,942,948,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] (by decide +kernel) (by apply splitCells 46 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 919 [901,903,906,909,912,915,919] [923,927,932,937,942,948,949] (by exact splitCrowded 906 [901,903,906] [909,912,915,919] (by apply splitCrowded 901 [901] [903,906] <;> decide +kernel) (by apply splitCrowded 912 [909,912] [915,919] <;> decide +kernel)) (by exact splitCrowded 932 [923,927,932] [937,942,948,949] (by apply splitCrowded 923 [923] [927,932] <;> decide +kernel) (by apply splitCrowded 942 [937,942] [948,949] <;> decide +kernel)))

theorem band16 : FiniteCuts19227.Band 16 16 900 949 :=
  combine ReachPanel.latest (by decide) (by decide) (by decide) part16to16 part16to17

end JSP233.ReachWindow
