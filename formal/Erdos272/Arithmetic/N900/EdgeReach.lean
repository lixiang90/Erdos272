module

public import Erdos272.Certificates.N900.ReachBands

@[expose] public section
namespace JSP233.ReachWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17to17 : List Row :=
  [mark 41 1 2,mark 45 1 21,mark 46 1 21,mark 48 1 8,
   mark 49 1 46,mark 51 1 32,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 57 1 35,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 65 1 50,mark 29 2 17,mark 32 2 16,
   mark 34 2 15,mark 35 2 13,mark 36 2 6,mark 37 2 36,
   mark 39 2 26,mark 40 2 12,mark 41 2 29,mark 21 3 2,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 3 16,
   mark 15 4 7,mark 16 4 8,mark 17 4 18,mark 18 4 3,
   mark 19 4 19,mark 20 4 6,mark 21 4 9,pin 225 5 271]
private def layer17to17 : List Row :=
  [mark 41 1 19,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 47 1 53,mark 50 1 15,mark 52 1 22,mark 56 1 20,
   mark 58 1 27,mark 63 1 33,mark 64 1 32,mark 31 2 30,
   mark 33 2 19,mark 35 2 15,mark 38 2 17]
private theorem part17to17 : Slice ReachPanel.latest 17 17 12 900 949 :=
  slices ReachPanel.latest (h:=1534) rows17to17 layer17to17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    16 12 [483,941,1150,1222] [11,13,15,17] [901,904,907,910,913,917,921,925,930,936,942,948,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 48 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 917 [901,904,907,910,913,917] [921,925,930,936,942,948,949] (by exact splitCrowded 907 [901,904,907] [910,913,917] (by apply splitCrowded 901 [901] [904,907] <;> decide +kernel) (by apply splitCrowded 910 [910] [913,917] <;> decide +kernel)) (by exact splitCrowded 930 [921,925,930] [936,942,948,949] (by apply splitCrowded 921 [921] [925,930] <;> decide +kernel) (by apply splitCrowded 942 [936,942] [948,949] <;> decide +kernel)))

private def rows17to18 : List Row :=
  [mark 46 1 21,mark 61 1 27,mark 35 2 17,mark 29 3 11,
   pin 225 5 249]
private def layer17to18 : List Row :=
  [mark 41 1 36,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 33,mark 62 1 29,
   mark 63 1 33,mark 64 1 28,mark 29 2 19,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 11,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 12,mark 21 3 4,mark 22 3 9,
   mark 23 3 25,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 4,mark 16 4 8,
   mark 17 4 18,mark 18 4 3,mark 19 4 19,mark 20 4 6,
   mark 21 4 7]
private theorem part17to18 : Slice ReachPanel.latest 17 18 16 900 949 :=
  slices ReachPanel.latest (h:=1458) rows17to18 layer17to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    17 16 [47] [13,16,17] [902,906,910,914,918,923,928,934,940,946,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 48 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 918 [902,906,910,914,918] [923,928,934,940,946,949] (by apply splitCrowded 906 [902,906] [910,914,918] <;> decide +kernel) (by apply splitCrowded 934 [923,928,934] [940,946,949] <;> decide +kernel))

theorem band17 : FiniteCuts19227.Band 17 17 900 949 :=
  combine ReachPanel.latest (by decide) (by decide) (by decide) part17to17 part17to18

end JSP233.ReachWindow
