module

public import Erdos272.Certificates.N900.ReachBands

@[expose] public section
namespace JSP233.ReachWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19to19 : List Row :=
  [mark 39 1 23,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 46 1 7,mark 47 1 53,mark 48 1 8,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 55 1 42,
   mark 56 1 20,mark 58 1 27,mark 61 1 9,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 21 3 2,mark 22 3 9,
   mark 23 3 25,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 9,mark 17 4 18,mark 18 4 3,
   mark 19 4 19,mark 20 4 6,mark 21 4 10,pin 225 5 203]
private def layer19to19 : List Row :=
  [mark 40 1 12,mark 45 1 21,mark 46 1 15,mark 49 1 46,
   mark 53 1 60,mark 54 1 9,mark 57 1 35,mark 59 1 70,
   mark 28 2 1,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 1,mark 38 2 17,
   mark 39 2 3]
private theorem part19to19 : Slice ReachPanel.latest 19 19 14 900 949 :=
  slices ReachPanel.latest (h:=1271) rows19to19 layer19to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    18 14 [365,711,952,1013] [12,15,16,17,18,19] [900,901,902,904,906,908,910,912,915,918,921,924,927,930,934,938,942,946,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 47 [32,33,34,35,36,37,38,39,40,41,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 915 [900,901,902,904,906,908,910,912,915] [918,921,924,927,930,934,938,942,946,949] (by exact splitCrowded 904 [900,901,902,904] [906,908,910,912,915] (by exact splitCrowded 901 [900,901] [902,904] (by apply splitCrowded 900 [900] [901] <;> decide +kernel) (by apply splitCrowded 902 [902] [904] <;> decide +kernel)) (by exact splitCrowded 908 [906,908] [910,912,915] (by apply splitCrowded 906 [906] [908] <;> decide +kernel) (by exact splitCrowded 910 [910] [912,915] (by decide +kernel) (by apply splitCrowded 912 [912] [915] <;> decide +kernel)))) (by exact splitCrowded 930 [918,921,924,927,930] [934,938,942,946,949] (by exact splitCrowded 921 [918,921] [924,927,930] (by apply splitCrowded 918 [918] [921] <;> decide +kernel) (by exact splitCrowded 924 [924] [927,930] (by decide +kernel) (by apply splitCrowded 927 [927] [930] <;> decide +kernel))) (by exact splitCrowded 938 [934,938] [942,946,949] (by apply splitCrowded 934 [934] [938] <;> decide +kernel) (by exact splitCrowded 942 [942] [946,949] (by decide +kernel) (by apply splitCrowded 946 [946] [949] <;> decide +kernel)))))

private def rows19to20 : List Row :=
  [mark 39 1 21,mark 44 1 18,mark 38 2 3,mark 29 3 6,
   mark 23 4 4,pin 225 5 180]
private def layer19to20 : List Row :=
  [mark 38 1 8,mark 39 1 5,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 28,mark 29 2 23,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 6,mark 23 3 17,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 5,mark 19 4 19,mark 20 4 6,mark 21 4 11,
   mark 22 4 9,mark 23 4 5]
private theorem part19to20 : Slice ReachPanel.latest 19 20 18 900 949 :=
  slices ReachPanel.latest (h:=1197) rows19to20 layer19to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    19 18 [40] [15,18,19] [901,903,906,909,912,915,918,922,926,930,935,940,945,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 46 [33,34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 918 [901,903,906,909,912,915,918] [922,926,930,935,940,945,949] (by exact splitCrowded 906 [901,903,906] [909,912,915,918] (by decide +kernel) (by apply splitCrowded 912 [909,912] [915,918] <;> decide +kernel)) (by exact splitCrowded 930 [922,926,930] [935,940,945,949] (by decide +kernel) (by apply splitCrowded 940 [935,940] [945,949] <;> decide +kernel)))

theorem band19 : FiniteCuts19227.Band 19 19 900 949 :=
  combine ReachPanel.latest (by decide) (by decide) (by decide) part19to19 part19to20

end JSP233.ReachWindow
