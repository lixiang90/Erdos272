module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23to23 : List Row :=
  [mark 22 4 9,mark 23 4 25,mark 24 3 2,mark 24 4 2,
   mark 25 3 20,mark 26 3 11,mark 27 3 18,mark 31 2 27,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 10,
   mark 37 1 32,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 52,pin 225 5 78]
private def layer23to23 : List Row :=
  [mark 28 2 10,mark 29 2 33,mark 31 2 3,mark 35 1 18,
   mark 36 1 6,mark 37 1 5]
private theorem part23to23 : Slice ChainPanel.latest 23 23 18 775 799 :=
  slices ChainPanel.latest (h:=838) (ρ:=88) rows23to23 layer23to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
    22 18 [390,512,628,667] [11,16,19,23] [778,782,786,791,796,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 786 [778,782,786] [791,796,799] (by apply splitCrowded 778 [778] [782,786] <;> decide +kernel) (by apply splitCrowded 791 [791] [796,799] <;> decide +kernel))

private def rows23to24 : List Row :=
  [mark 23 4 5,mark 23 5 9,mark 24 4 4,mark 26 3 10,
   mark 27 3 19,mark 28 3 2,mark 31 2 4,mark 32 2 16,
   mark 33 2 19,mark 34 2 5,pin 225 5 41]
private def layer23to24 : List Row :=
  [mark 23 4 8,mark 24 3 2,mark 25 3 20,mark 26 3 2,
   mark 28 2 7,mark 29 2 33,mark 31 2 26,mark 34 1 11,
   mark 35 1 28,mark 36 1 6,mark 37 1 36,mark 38 1 17,
   mark 39 1 26,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 9]
private theorem part23to24 : Slice ChainPanel.latest 23 24 22 775 799 :=
  slices ChainPanel.latest (h:=728) (ρ:=100) rows23to24 layer23to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    23 22 [112] [23] [780,785,790,795,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 29 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band23 : FiniteCuts19227.Band 23 23 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part23to23 part23to24

end JSP233.OffsetWindow
