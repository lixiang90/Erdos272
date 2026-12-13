module

public import Erdos272.Certificates.N900.ReachBands

@[expose] public section
namespace JSP233.ReachWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22to22 : List Row :=
  [mark 38 1 17,mark 39 1 26,mark 41 1 48,mark 42 1 1,
   mark 44 1 18,mark 45 1 20,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 51 1 32,mark 53 1 60,mark 54 1 9,
   mark 26 3 10,mark 27 3 19,mark 28 3 10,mark 29 3 13,
   mark 21 4 6,mark 22 4 9,mark 23 4 19,mark 21 5 6,
   pin 225 5 126]
private def layer22to22 : List Row :=
  [mark 37 1 18,mark 40 1 12,mark 43 1 43,mark 45 1 1,
   mark 49 1 46,mark 50 1 15,mark 52 1 22,mark 55 1 39,
   mark 29 2 21,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 18,
   mark 23 3 6,mark 24 3 4,mark 25 3 20,mark 26 3 2]
private theorem part22to22 : Slice ReachPanel.latest 22 22 17 900 949 :=
  slices ReachPanel.latest (h:=1030) rows22to22 layer22to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    21 17 [316,531,739,823] [12,16,17,18,19,22] [900,901,903,905,907,909,911,913,915,918,920,923,926,929,932,935,938,941,945,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 918 [900,901,903,905,907,909,911,913,915,918] [920,923,926,929,932,935,938,941,945,949] (by exact splitCrowded 907 [900,901,903,905,907] [909,911,913,915,918] (by exact splitCrowded 901 [900,901] [903,905,907] (by apply splitCrowded 900 [900] [901] <;> decide +kernel) (by exact splitCrowded 903 [903] [905,907] (by decide +kernel) (by apply splitCrowded 905 [905] [907] <;> decide +kernel))) (by exact splitCrowded 911 [909,911] [913,915,918] (by apply splitCrowded 909 [909] [911] <;> decide +kernel) (by exact splitCrowded 913 [913] [915,918] (by decide +kernel) (by apply splitCrowded 915 [915] [918] <;> decide +kernel)))) (by exact splitCrowded 932 [920,923,926,929,932] [935,938,941,945,949] (by exact splitCrowded 923 [920,923] [926,929,932] (by apply splitCrowded 920 [920] [923] <;> decide +kernel) (by exact splitCrowded 926 [926] [929,932] (by decide +kernel) (by apply splitCrowded 929 [929] [932] <;> decide +kernel))) (by exact splitCrowded 938 [935,938] [941,945,949] (by apply splitCrowded 935 [935] [938] <;> decide +kernel) (by exact splitCrowded 941 [941] [945,949] (by decide +kernel) (by apply splitCrowded 945 [945] [949] <;> decide +kernel)))))

private def rows22to23 : List Row :=
  [mark 44 1 18,mark 48 1 8,mark 51 1 32,mark 52 1 10,
   mark 36 2 6,mark 37 2 28,mark 29 3 8,mark 23 4 3,
   mark 24 4 4,mark 25 4 10,mark 22 6 4,pin 225 5 107]
private def layer22to23 : List Row :=
  [mark 37 1 8,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 49 1 46,mark 50 1 15,
   mark 52 1 13,mark 53 1 60,mark 54 1 9,mark 55 1 29,
   mark 29 2 19,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 1,mark 25 3 10,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 3 8,
   mark 22 4 6,mark 23 4 23]
private theorem part22to23 : Slice ReachPanel.latest 22 23 21 900 949 :=
  slices ReachPanel.latest (h:=1001) rows22to23 layer22to23 [13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55]
    22 21 [73] [17,22] [903,907,911,915,920,924,929,934,939,944,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 35 [13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 920 [903,907,911,915,920] [924,929,934,939,944,949] (by decide +kernel) (by apply splitCrowded 934 [924,929,934] [939,944,949] <;> decide +kernel))

theorem band22 : FiniteCuts19227.Band 22 22 900 949 :=
  combine ReachPanel.latest (by decide) (by decide) (by decide) part22to22 part22to23

end JSP233.ReachWindow
