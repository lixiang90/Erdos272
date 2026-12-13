module

public import Erdos272.Certificates.N900.ReachBands

@[expose] public section
namespace JSP233.ReachWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows15to15 : List Row :=
  [mark 39 1 3,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 61 1 60,
   mark 62 1 29,mark 63 1 29,mark 64 1 32,mark 65 1 59,
   mark 66 1 5,mark 67 1 22,mark 25 2 17,mark 26 2 11,
   mark 27 2 19,mark 28 2 10,mark 29 2 33,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 23,
   mark 13 3 12,mark 14 3 5,mark 15 3 7,mark 16 3 8,
   mark 17 3 18,mark 18 3 3,mark 19 3 19,mark 20 3 6,
   mark 21 3 11,mark 22 3 9,mark 23 3 25,mark 24 3 4,
   mark 25 3 3,pin 225 4 393]
private def layer15to15 : List Row :=
  [mark 53 1 60,mark 59 1 70,mark 63 1 4]
private theorem part15to15 : Slice ReachPanel.latest 15 15 10 900 949 :=
  slices ReachPanel.latest (h:=1692) rows15to15 layer15to15 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    14 10 [712,1128,1269,1272] [13,15] [901,903,905,908,911,914,918,922,926,930,935,940,946,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 48 [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 918 [901,903,905,908,911,914,918] [922,926,930,935,940,946,949] (by exact splitCrowded 905 [901,903,905] [908,911,914,918] (by apply splitCrowded 901 [901] [903,905] <;> decide +kernel) (by apply splitCrowded 911 [908,911] [914,918] <;> decide +kernel)) (by exact splitCrowded 930 [922,926,930] [935,940,946,949] (by apply splitCrowded 922 [922] [926,930] <;> decide +kernel) (by apply splitCrowded 940 [935,940] [946,949] <;> decide +kernel)))

private def rows15to16 : List Row :=
  [mark 61 1 44,mark 25 2 1,mark 32 2 9,mark 21 3 9,
   mark 24 3 4,pin 225 4 353,pin 225 5 14]
private def layer15to16 : List Row :=
  [mark 39 1 7,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 61 1 16,mark 62 1 29,mark 63 1 33,
   mark 64 1 32,mark 65 1 52,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 7,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 19,mark 14 3 5,
   mark 15 3 7,mark 16 3 8,mark 17 3 18,mark 18 3 3,
   mark 19 3 19,mark 20 3 6,mark 21 3 3,mark 22 3 9,
   mark 23 3 25,mark 25 3 19]
private theorem part15to16 : Slice ReachPanel.latest 15 16 14 900 949 :=
  slices ReachPanel.latest (h:=1632) rows15to16 layer15to16 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    15 14 [44] [14,15] [900,902,904,906,909,912,915,918,922,926,930,935,940,945,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 47 [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 915 [900,902,904,906,909,912,915] [918,922,926,930,935,940,945,949] (by exact splitCrowded 904 [900,902,904] [906,909,912,915] (by apply splitCrowded 900 [900] [902,904] <;> decide +kernel) (by apply splitCrowded 909 [906,909] [912,915] <;> decide +kernel)) (by exact splitCrowded 930 [918,922,926,930] [935,940,945,949] (by apply splitCrowded 922 [918,922] [926,930] <;> decide +kernel) (by apply splitCrowded 940 [935,940] [945,949] <;> decide +kernel)))

theorem band15 : FiniteCuts19227.Band 15 15 900 949 :=
  combine ReachPanel.latest (by decide) (by decide) (by decide) part15to15 part15to16

end JSP233.ReachWindow
