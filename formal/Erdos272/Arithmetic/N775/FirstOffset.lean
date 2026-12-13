module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows18to18 : List Row :=
  [mark 17 4 17,mark 18 4 12,mark 19 4 19,mark 20 4 6,
   mark 21 3 7,mark 21 4 3,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 4,mark 31 2 30,mark 34 2 15,
   mark 38 2 17,mark 39 2 10,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 48 1 8,
   mark 50 1 5,mark 53 1 60,mark 55 1 42,mark 58 1 27,
   mark 59 1 70,pin 225 5 232]
private def layer18to18 : List Row :=
  [mark 29 2 29,mark 32 2 16,mark 33 2 19,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 39 2 16,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 49 1 46,mark 50 1 11,
   mark 51 1 32,mark 52 1 22,mark 54 1 9,mark 56 1 20,
   mark 57 1 35,mark 61 1 23]
private theorem part18to18 : Slice ChainPanel.latest 18 18 13 775 799 :=
  slices ChainPanel.latest (h:=1374) (ρ:=60) rows18to18 layer18to18 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    17 13 [394,766,1030,1099] [11,13,14,15,16,17,18] [776,778,780,782,784,786,788,791,794,797,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 47 [33,34,35,36,37,38,39,40,41,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 784 [776,778,780,782,784] [786,788,791,794,797,799] (by exact splitCrowded 778 [776,778] [780,782,784] (by apply splitCrowded 776 [776] [778] <;> decide +kernel) (by exact splitCrowded 780 [780] [782,784] (by decide +kernel) (by apply splitCrowded 782 [782] [784] <;> decide +kernel))) (by exact splitCrowded 791 [786,788,791] [794,797,799] (by exact splitCrowded 786 [786] [788,791] (by decide +kernel) (by apply splitCrowded 788 [788] [791] <;> decide +kernel)) (by exact splitCrowded 794 [794] [797,799] (by decide +kernel) (by apply splitCrowded 797 [797] [799] <;> decide +kernel))))

private def rows18to19 : List Row :=
  [mark 17 4 1,mark 21 4 10,mark 22 3 8,mark 23 3 7,
   mark 33 2 19,mark 38 2 7,pin 225 5 202]
private def layer18to19 : List Row :=
  [mark 18 4 17,mark 19 4 19,mark 20 4 6,mark 21 4 2,
   mark 23 3 18,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 2 32,mark 29 3 1,
   mark 31 2 30,mark 32 2 16,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 10,mark 39 1 23,
   mark 39 2 4,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 9]
private theorem part18to19 : Slice ChainPanel.latest 18 19 17 775 799 :=
  slices ChainPanel.latest (h:=1265) (ρ:=65) rows18to19 layer18to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    18 17 [67] [14,17,18] [775,776,778,780,782,784,786,788,790,792,795,798,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 46 [32,33,34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 784 [775,776,778,780,782,784] [786,788,790,792,795,798,799] (by apply splitCrowded 778 [775,776,778] [780,782,784] <;> decide +kernel) (by exact splitCrowded 790 [786,788,790] [792,795,798,799] (by decide +kernel) (by apply splitCrowded 795 [792,795] [798,799] <;> decide +kernel)))

theorem band18 : FiniteCuts19227.Band 18 18 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part18to18 part18to19

end JSP233.OffsetWindow
