module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22to22 : List Row :=
  [mark 21 4 5,mark 21 5 5,mark 22 4 9,mark 23 4 14,
   mark 27 3 13,mark 28 3 8,mark 41 1 13,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 6,
   pin 225 5 103]
private def layer22to22 : List Row :=
  [mark 23 3 11,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 6,mark 28 2 2,mark 29 2 33,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 1 10,
   mark 35 2 18,mark 36 1 6,mark 37 1 36,mark 38 1 17,
   mark 39 1 26,mark 40 1 12,mark 41 1 36]
private theorem part22to22 : Slice ChainPanel.latest 22 22 17 775 799 :=
  slices ChainPanel.latest (h:=914) (ρ:=78) rows22to22 layer22to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50]
    21 17 [314,476,633,731] [11,14,15,17,18,19,22] [777,780,783,786,789,792,795,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 32 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 786 [777,780,783,786] [789,792,795,799] (by exact splitCrowded 780 [777,780] [783,786] (by apply splitCrowded 777 [777] [780] <;> decide +kernel) (by apply splitCrowded 783 [783] [786] <;> decide +kernel)) (by exact splitCrowded 792 [789,792] [795,799] (by apply splitCrowded 789 [789] [792] <;> decide +kernel) (by apply splitCrowded 795 [795] [799] <;> decide +kernel)))

private def rows22to23 : List Row :=
  [mark 22 4 5,mark 22 6 3,mark 23 4 11,mark 24 4 4,
   mark 25 4 1,mark 27 3 14,mark 32 2 6,mark 33 2 19,
   mark 34 2 15,mark 35 2 4,pin 225 5 68]
private def layer22to23 : List Row :=
  [mark 23 4 14,mark 25 3 19,mark 26 3 11,mark 27 2 2,
   mark 27 3 4,mark 28 2 10,mark 29 2 33,mark 31 2 30,
   mark 32 2 10,mark 35 1 24,mark 36 1 6,mark 37 1 36,
   mark 38 1 17,mark 39 1 26,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 31]
private theorem part22to23 : Slice ChainPanel.latest 22 23 21 775 799 :=
  slices ChainPanel.latest (h:=807) (ρ:=88) rows22to23 layer22to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
    22 21 [99] [18,22] [779,784,789,794,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band22 : FiniteCuts19227.Band 22 22 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part22to22 part22to23

end JSP233.OffsetWindow
