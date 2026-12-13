module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19to19 : List Row :=
  [mark 18 4 17,mark 19 4 19,mark 20 4 6,mark 21 3 1,
   mark 21 4 10,mark 22 3 9,mark 23 3 25,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 3 19,mark 28 3 4,
   mark 32 2 4,mark 34 2 15,mark 40 1 12,mark 41 1 48,
   mark 43 1 43,mark 45 1 21,mark 49 1 46,mark 53 1 25,
   mark 55 1 42,mark 57 1 20,pin 225 5 189]
private def layer19to19 : List Row :=
  [mark 28 2 5,mark 29 2 33,mark 31 2 30,mark 32 2 13,
   mark 33 2 19,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 1 13,mark 38 2 3,mark 39 1 26,mark 42 1 1,
   mark 44 1 18,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 36,
   mark 54 1 9,mark 56 1 20]
private theorem part19to19 : Slice ChainPanel.latest 19 19 14 775 799 :=
  slices ChainPanel.latest (h:=1201) (ρ:=65) rows19to19 layer19to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    18 14 [326,627,900,957] [10,13,14,15,16,17,18,19] [775,776,777,778,779,780,781,782,783,784,785,786,788,790,792,794,796,798,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 45 [32,33,34,35,36,37,38,39,40,41,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 783 [775,776,777,778,779,780,781,782,783] [784,785,786,788,790,792,794,796,798,799] (by exact splitCrowded 778 [775,776,777,778] [779,780,781,782,783] (by exact splitCrowded 776 [775,776] [777,778] (by apply splitCrowded 775 [775] [776] <;> decide +kernel) (by apply splitCrowded 777 [777] [778] <;> decide +kernel)) (by exact splitCrowded 780 [779,780] [781,782,783] (by apply splitCrowded 779 [779] [780] <;> decide +kernel) (by exact splitCrowded 781 [781] [782,783] (by decide +kernel) (by apply splitCrowded 782 [782] [783] <;> decide +kernel)))) (by exact splitCrowded 790 [784,785,786,788,790] [792,794,796,798,799] (by exact splitCrowded 785 [784,785] [786,788,790] (by apply splitCrowded 784 [784] [785] <;> decide +kernel) (by exact splitCrowded 786 [786] [788,790] (by decide +kernel) (by apply splitCrowded 788 [788] [790] <;> decide +kernel))) (by exact splitCrowded 794 [792,794] [796,798,799] (by apply splitCrowded 792 [792] [794] <;> decide +kernel) (by exact splitCrowded 796 [796] [798,799] (by decide +kernel) (by apply splitCrowded 798 [798] [799] <;> decide +kernel)))))

private def rows19to20 : List Row :=
  [mark 19 4 10,mark 27 3 6,mark 28 3 9,mark 37 2 16,
   pin 225 5 162]
private def layer19to20 : List Row :=
  [mark 19 4 8,mark 20 4 6,mark 21 4 11,mark 22 4 9,
   mark 23 3 22,mark 23 4 4,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 13,mark 28 2 1,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 1 18,mark 37 2 2,
   mark 38 1 17,mark 39 1 26,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 16]
private theorem part19to20 : Slice ChainPanel.latest 19 20 18 775 799 :=
  slices ChainPanel.latest (h:=1108) (ρ:=65) rows19to20 layer19to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    19 18 [68] [14,17,18,19] [776,778,780,782,784,786,789,792,795,798,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 44 [33,34,35,36,37,38,39,40,41,42,43] [44,45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 784 [776,778,780,782,784] [786,789,792,795,798,799] (by exact splitCrowded 778 [776,778] [780,782,784] (by decide +kernel) (by apply splitCrowded 780 [780] [782,784] <;> decide +kernel)) (by exact splitCrowded 792 [786,789,792] [795,798,799] (by apply splitCrowded 786 [786] [789,792] <;> decide +kernel) (by apply splitCrowded 795 [795] [798,799] <;> decide +kernel)))

theorem band19 : FiniteCuts19227.Band 19 19 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part19to19 part19to20

end JSP233.OffsetWindow
