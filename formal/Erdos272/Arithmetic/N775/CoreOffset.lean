module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21to21 : List Row :=
  [mark 20 4 3,mark 20 5 3,mark 21 4 11,mark 22 4 9,
   mark 23 3 5,mark 23 4 19,mark 24 3 4,mark 25 3 8,
   mark 37 1 5,mark 38 1 17,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 52 1 22,pin 225 5 128]
private def layer21to21 : List Row :=
  [mark 25 3 12,mark 26 3 11,mark 27 3 19,mark 28 2 6,
   mark 28 3 5,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 1 22,mark 37 2 9,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 51 1 32]
private theorem part21to21 : Slice ChainPanel.latest 21 21 16 775 799 :=
  slices ChainPanel.latest (h:=989) (ρ:=65) rows21to21 layer21to21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52]
    20 16 [292,497,694,791] [11,14,16,17,18,19,21] [775,776,777,778,779,780,781,782,783,784,785,786,788,790,792,794,796,798,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 33 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 783 [775,776,777,778,779,780,781,782,783] [784,785,786,788,790,792,794,796,798,799] (by exact splitCrowded 778 [775,776,777,778] [779,780,781,782,783] (by exact splitCrowded 776 [775,776] [777,778] (by apply splitCrowded 775 [775] [776] <;> decide +kernel) (by apply splitCrowded 777 [777] [778] <;> decide +kernel)) (by exact splitCrowded 780 [779,780] [781,782,783] (by apply splitCrowded 779 [779] [780] <;> decide +kernel) (by exact splitCrowded 781 [781] [782,783] (by decide +kernel) (by apply splitCrowded 782 [782] [783] <;> decide +kernel)))) (by exact splitCrowded 790 [784,785,786,788,790] [792,794,796,798,799] (by exact splitCrowded 785 [784,785] [786,788,790] (by apply splitCrowded 784 [784] [785] <;> decide +kernel) (by exact splitCrowded 786 [786] [788,790] (by decide +kernel) (by apply splitCrowded 788 [788] [790] <;> decide +kernel))) (by exact splitCrowded 794 [792,794] [796,798,799] (by apply splitCrowded 792 [792] [794] <;> decide +kernel) (by exact splitCrowded 796 [796] [798,799] (by decide +kernel) (by apply splitCrowded 798 [798] [799] <;> decide +kernel)))))

private def rows21to22 : List Row :=
  [mark 21 5 5,mark 23 4 3,mark 26 3 2,mark 27 3 19,
   mark 28 3 4,mark 33 2 14,mark 35 2 9,pin 225 5 97]
private def layer21to22 : List Row :=
  [mark 21 4 5,mark 22 4 9,mark 23 3 13,mark 23 4 9,
   mark 24 3 4,mark 25 3 20,mark 26 3 9,mark 28 2 6,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 5,
   mark 34 2 15,mark 35 1 20,mark 36 1 6,mark 37 1 36,
   mark 38 1 17,mark 39 1 26,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 28]
private theorem part21to22 : Slice ChainPanel.latest 21 22 20 775 799 :=
  slices ChainPanel.latest (h:=884) (ρ:=78) rows21to22 layer21to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49]
    21 20 [84] [16,20,21] [778,782,786,791,796,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 32 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 786 [778,782,786] [791,796,799] <;> decide +kernel)

theorem band21 : FiniteCuts19227.Band 21 21 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part21to21 part21to22

end JSP233.OffsetWindow
