module

public import Erdos272.Certificates.N900.ReachBands

@[expose] public section
namespace JSP233.ReachWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20to20 : List Row :=
  [mark 42 1 1,mark 43 1 43,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 49 1 45,mark 50 1 15,mark 52 1 22,
   mark 55 1 42,mark 56 1 20,mark 58 1 27,mark 59 1 1,
   mark 34 2 10,mark 23 3 19,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 3 6,
   mark 19 4 19,mark 20 4 6,mark 21 4 11,mark 22 4 9,
   mark 23 4 7,mark 18 5 1,pin 225 5 173]
private def layer20to20 : List Row :=
  [mark 37 1 2,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 44 1 18,mark 48 1 8,mark 49 1 1,
   mark 51 1 32,mark 53 1 60,mark 54 1 9,mark 57 1 35,
   mark 29 2 28,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 5,mark 35 2 28,mark 36 2 6,mark 37 2 35]
private theorem part20to20 : Slice ReachPanel.latest 20 20 15 900 949 :=
  slices ReachPanel.latest (h:=1163) rows20to20 layer20to20 [12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    19 15 [310,606,870,929] [12,15,16,17,18,19,20] [900,901,902,903,904,905,906,908,910,912,914,916,918,920,923,926,929,932,935,938,942,946,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 47 [34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 914 [900,901,902,903,904,905,906,908,910,912,914] [916,918,920,923,926,929,932,935,938,942,946,949] (by exact splitCrowded 904 [900,901,902,903,904] [905,906,908,910,912,914] (by exact splitCrowded 901 [900,901] [902,903,904] (by apply splitCrowded 900 [900] [901] <;> decide +kernel) (by exact splitCrowded 902 [902] [903,904] (by decide +kernel) (by apply splitCrowded 903 [903] [904] <;> decide +kernel))) (by exact splitCrowded 908 [905,906,908] [910,912,914] (by exact splitCrowded 905 [905] [906,908] (by decide +kernel) (by apply splitCrowded 906 [906] [908] <;> decide +kernel)) (by exact splitCrowded 910 [910] [912,914] (by decide +kernel) (by apply splitCrowded 912 [912] [914] <;> decide +kernel)))) (by exact splitCrowded 929 [916,918,920,923,926,929] [932,935,938,942,946,949] (by exact splitCrowded 920 [916,918,920] [923,926,929] (by exact splitCrowded 916 [916] [918,920] (by decide +kernel) (by apply splitCrowded 918 [918] [920] <;> decide +kernel)) (by exact splitCrowded 923 [923] [926,929] (by decide +kernel) (by apply splitCrowded 926 [926] [929] <;> decide +kernel))) (by exact splitCrowded 938 [932,935,938] [942,946,949] (by exact splitCrowded 932 [932] [935,938] (by decide +kernel) (by apply splitCrowded 935 [935] [938] <;> decide +kernel)) (by exact splitCrowded 942 [942] [946,949] (by decide +kernel) (by apply splitCrowded 946 [946] [949] <;> decide +kernel)))))

private def rows20to21 : List Row :=
  [mark 41 1 14,mark 46 1 21,mark 37 2 15,mark 38 2 9,
   mark 23 4 6,mark 20 5 4,pin 225 5 151]
private def layer20to21 : List Row :=
  [mark 38 1 9,mark 39 1 26,mark 40 1 12,mark 41 1 34,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 29,mark 29 2 23,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 21,mark 23 3 1,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 10,mark 20 4 2,mark 21 4 11,
   mark 22 4 9,mark 23 4 20]
private theorem part20to21 : Slice ReachPanel.latest 20 21 19 900 949 :=
  slices ReachPanel.latest (h:=1107) rows20to21 layer20to21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    20 19 [52] [15,18,19,20] [902,905,909,912,916,920,924,928,932,936,941,946,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 46 [34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 920 [902,905,909,912,916,920] [924,928,932,936,941,946,949] (by exact splitCrowded 909 [902,905,909] [912,916,920] (by apply splitCrowded 902 [902] [905,909] <;> decide +kernel) (by apply splitCrowded 912 [912] [916,920] <;> decide +kernel)) (by exact splitCrowded 932 [924,928,932] [936,941,946,949] (by apply splitCrowded 924 [924] [928,932] <;> decide +kernel) (by apply splitCrowded 941 [936,941] [946,949] <;> decide +kernel)))

theorem band20 : FiniteCuts19227.Band 20 20 900 949 :=
  combine ReachPanel.latest (by decide) (by decide) (by decide) part20to20 part20to21

end JSP233.ReachWindow
