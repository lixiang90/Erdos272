module

public import Erdos272.Certificates.N900.ReachBands

@[expose] public section
namespace JSP233.ReachWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25to25 : List Row :=
  [mark 39 1 25,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 13,mark 32 2 8,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 1,mark 27 3 19,mark 28 3 10,
   mark 29 3 33,mark 31 3 11,mark 23 4 10,mark 24 4 4,
   mark 25 4 19,mark 26 4 11,mark 25 5 1,mark 23 6 4,
   pin 225 5 80]
private def layer25to25 : List Row :=
  [mark 31 2 19,mark 32 2 9]
private theorem part25to25 : Slice ReachPanel.latest 25 25 20 900 949 :=
  slices ReachPanel.latest (h:=1000) rows25to25 layer25to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    24 20 [499,638,750,800] [15,25] [902,906,910,915,920,925,930,936,942,948,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] (by decide +kernel) (by apply splitCells 46 [36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 920 [902,906,910,915,920] [925,930,936,942,948,949] (by decide +kernel) (by apply splitCrowded 936 [925,930,936] [942,948,949] <;> decide +kernel))

private def rows25to26 : List Row :=
  [mark 46 1 21,mark 48 1 8,mark 50 1 15,mark 52 1 22,
   mark 54 1 9,mark 57 1 18,mark 38 2 6,mark 39 2 16,
   mark 31 3 11,mark 32 3 12,mark 26 4 3,mark 27 4 10,
   mark 24 5 3,mark 27 5 10,pin 225 6 55]
private def layer25to26 : List Row :=
  [mark 39 1 10,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 47 1 53,
   mark 49 1 46,mark 51 1 32,mark 53 1 60,mark 55 1 42,
   mark 56 1 20,mark 32 2 5,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 11,
   mark 29 3 33,mark 31 3 19,mark 25 4 9,mark 26 4 8,
   mark 28 4 10,mark 25 5 12]
private theorem part25to26 : Slice ReachPanel.latest 25 26 24 900 949 :=
  slices ReachPanel.latest (h:=1000) rows25to26 layer25to26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    25 24 [94] [25] [906,913,920,928,936,945,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band25 : FiniteCuts19227.Band 25 25 900 949 :=
  combine ReachPanel.latest (by decide) (by decide) (by decide) part25to25 part25to26

end JSP233.ReachWindow
