module

public import Erdos272.Certificates.N900.ReachBands

@[expose] public section
namespace JSP233.ReachWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows18to18 : List Row :=
  [mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 49 1 46,
   mark 51 1 32,mark 53 1 16,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 63 1 1,mark 29 2 29,mark 31 2 30,mark 32 2 6,
   mark 37 2 36,mark 38 2 17,mark 40 2 2,mark 21 3 8,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 3 5,
   mark 16 4 8,mark 17 4 18,mark 18 4 3,mark 19 4 19,
   mark 20 4 6,mark 21 4 4,pin 225 5 234]
private def layer18to18 : List Row :=
  [mark 40 1 11,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 50 1 15,mark 52 1 22,
   mark 53 1 44,mark 57 1 35,mark 58 1 27,mark 32 2 10,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 39 2 26]
private theorem part18to18 : Slice ReachPanel.latest 18 18 13 900 949 :=
  slices ReachPanel.latest (h:=1383) rows18to18 layer18to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    17 13 [414,816,1036,1106] [12,14,15,16,18] [901,903,905,908,911,914,917,920,924,928,932,936,940,945,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] (by decide +kernel) (by apply splitCells 47 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 917 [901,903,905,908,911,914,917] [920,924,928,932,936,940,945,949] (by exact splitCrowded 905 [901,903,905] [908,911,914,917] (by apply splitCrowded 901 [901] [903,905] <;> decide +kernel) (by apply splitCrowded 911 [908,911] [914,917] <;> decide +kernel)) (by exact splitCrowded 932 [920,924,928,932] [936,940,945,949] (by apply splitCrowded 924 [920,924] [928,932] <;> decide +kernel) (by apply splitCrowded 940 [936,940] [945,949] <;> decide +kernel)))

private def rows18to19 : List Row :=
  [mark 42 1 1,mark 48 1 8,mark 51 1 14,mark 56 1 20,
   mark 34 2 14,mark 27 3 8,mark 21 4 5,mark 22 4 1,
   pin 225 5 214]
private def layer18to19 : List Row :=
  [mark 39 1 7,mark 40 1 12,mark 41 1 48,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 49 1 46,mark 50 1 15,mark 51 1 18,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 53,mark 29 2 27,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 2,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 19,mark 22 3 9,mark 23 3 25,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 3 11,mark 28 3 10,
   mark 29 3 7,mark 17 4 18,mark 18 4 3,mark 19 4 19,
   mark 20 4 6,mark 21 4 7]
private theorem part18to19 : Slice ReachPanel.latest 18 19 17 900 949 :=
  slices ReachPanel.latest (h:=1326) rows18to19 layer18to19 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    18 17 [41] [14,17,18] [901,903,906,909,912,915,918,922,926,930,935,940,945,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 47 [33,34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 918 [901,903,906,909,912,915,918] [922,926,930,935,940,945,949] (by exact splitCrowded 906 [901,903,906] [909,912,915,918] (by decide +kernel) (by apply splitCrowded 912 [909,912] [915,918] <;> decide +kernel)) (by exact splitCrowded 930 [922,926,930] [935,940,945,949] (by decide +kernel) (by apply splitCrowded 940 [935,940] [945,949] <;> decide +kernel)))

theorem band18 : FiniteCuts19227.Band 18 18 900 949 :=
  combine ReachPanel.latest (by decide) (by decide) (by decide) part18to18 part18to19

end JSP233.ReachWindow
