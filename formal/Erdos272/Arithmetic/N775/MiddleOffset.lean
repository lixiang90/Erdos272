module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20to20 : List Row :=
  [mark 19 4 19,mark 20 4 6,mark 21 4 11,mark 22 4 9,
   mark 23 3 13,mark 23 4 3,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 7,mark 37 1 22,
   mark 40 1 12,mark 41 1 48,mark 46 1 8,mark 47 1 53,
   mark 48 1 8,mark 50 1 15,mark 53 1 60,mark 54 1 9,
   mark 55 1 4,pin 225 5 159]
private def layer20to20 : List Row :=
  [mark 23 3 9,mark 28 2 3,mark 29 2 33,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 14,mark 38 1 17,mark 39 1 26,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 13,mark 49 1 46,mark 51 1 32,mark 52 1 22]
private theorem part20to20 : Slice ChainPanel.latest 20 20 15 775 799 :=
  slices ChainPanel.latest (h:=1093) (ρ:=65) rows20to20 layer20to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    19 15 [307,564,810,874] [11,14,15,16,17,18,20] [775,776,777,778,779,780,781,782,783,784,785,786,787,788,790,792,794,796,798,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 44 [33,34,35,36,37,38,39,40,41,42,43] [44,45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 784 [775,776,777,778,779,780,781,782,783,784] [785,786,787,788,790,792,794,796,798,799] (by exact splitCrowded 779 [775,776,777,778,779] [780,781,782,783,784] (by exact splitCrowded 776 [775,776] [777,778,779] (by apply splitCrowded 775 [775] [776] <;> decide +kernel) (by exact splitCrowded 777 [777] [778,779] (by decide +kernel) (by apply splitCrowded 778 [778] [779] <;> decide +kernel))) (by exact splitCrowded 781 [780,781] [782,783,784] (by apply splitCrowded 780 [780] [781] <;> decide +kernel) (by exact splitCrowded 782 [782] [783,784] (by decide +kernel) (by apply splitCrowded 783 [783] [784] <;> decide +kernel)))) (by exact splitCrowded 790 [785,786,787,788,790] [792,794,796,798,799] (by exact splitCrowded 786 [785,786] [787,788,790] (by apply splitCrowded 785 [785] [786] <;> decide +kernel) (by exact splitCrowded 787 [787] [788,790] (by decide +kernel) (by apply splitCrowded 788 [788] [790] <;> decide +kernel))) (by exact splitCrowded 794 [792,794] [796,798,799] (by apply splitCrowded 792 [792] [794] <;> decide +kernel) (by exact splitCrowded 796 [796] [798,799] (by decide +kernel) (by apply splitCrowded 798 [798] [799] <;> decide +kernel)))))

private def rows20to21 : List Row :=
  [mark 20 5 3,mark 23 3 5,mark 23 4 13,mark 24 3 4,
   mark 34 2 15,mark 35 2 9,mark 36 2 6,mark 37 2 9,
   pin 225 5 128]
private def layer20to21 : List Row :=
  [mark 20 4 3,mark 21 4 11,mark 22 4 9,mark 23 4 6,
   mark 25 3 20,mark 26 3 11,mark 27 3 19,mark 28 2 6,
   mark 28 3 5,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 35 2 19,mark 37 1 27,mark 38 1 17,
   mark 39 1 26,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22]
private theorem part20to21 : Slice ChainPanel.latest 20 21 19 775 799 :=
  slices ChainPanel.latest (h:=989) (ρ:=65) rows20to21 layer20to21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52]
    20 19 [84] [15,18,19,20] [777,780,783,786,789,792,796,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 33 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 786 [777,780,783,786] [789,792,796,799] (by apply splitCrowded 780 [777,780] [783,786] <;> decide +kernel) (by apply splitCrowded 792 [789,792] [796,799] <;> decide +kernel))

theorem band20 : FiniteCuts19227.Band 20 20 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part20to20 part20to21

end JSP233.OffsetWindow
