module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows15to15 : List Row :=
  [mark 13 3 12,mark 14 3 5,mark 15 3 7,mark 16 3 8,
   mark 17 3 18,mark 18 3 3,mark 19 3 19,mark 20 3 6,
   mark 21 3 11,mark 22 3 9,mark 23 3 25,mark 24 3 4,
   mark 25 2 4,mark 25 3 16,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 1 24,mark 41 2 24,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 31,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 61 1 60,mark 63 1 33,mark 64 1 32,
   mark 65 1 59,mark 66 1 5,mark 67 1 67,mark 68 1 30,
   mark 69 1 42,pin 225 5 432]
private def layer15to15 : List Row :=
  [mark 46 1 21,mark 49 1 15,mark 55 1 42,mark 59 1 70,
   mark 62 1 29]
private theorem part15to15 : Slice ChainPanel.latest 15 15 10 775 799 :=
  slices ChainPanel.latest (h:=1848) (ρ:=0) rows15to15 layer15to15 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69]
    14 10 [747,1232,1386,1389] [11,15] [777,780,783,786,790,794,798,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 50 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 786 [777,780,783,786] [790,794,798,799] (by apply splitCrowded 780 [777,780] [783,786] <;> decide +kernel) (by apply splitCrowded 794 [790,794] [798,799] <;> decide +kernel))

private def rows15to16 : List Row :=
  [mark 24 3 4,mark 25 3 6,mark 26 3 3,mark 33 2 10,
   mark 57 1 2,pin 225 5 379]
private def layer15to16 : List Row :=
  [mark 15 3 11,mark 16 3 8,mark 17 3 18,mark 18 3 3,
   mark 19 3 19,mark 20 3 6,mark 21 3 11,mark 22 3 9,
   mark 23 3 25,mark 25 3 15,mark 26 2 7,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 9,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 1 8,
   mark 40 2 5,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 33,mark 58 1 27,mark 59 1 70,
   mark 61 1 60,mark 62 1 29,mark 63 1 33,mark 64 1 32,
   mark 65 1 44]
private theorem part15to16 : Slice ChainPanel.latest 15 16 14 775 799 :=
  slices ChainPanel.latest (h:=1678) (ρ:=42) rows15to16 layer15to16 [11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    15 14 [44] [12,14,15] [778,782,786,791,796,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 49 [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 786 [778,782,786] [791,796,799] (by apply splitCrowded 778 [778] [782,786] <;> decide +kernel) (by apply splitCrowded 791 [791] [796,799] <;> decide +kernel))

theorem band15 : FiniteCuts19227.Band 15 15 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part15to15 part15to16

end JSP233.OffsetWindow
