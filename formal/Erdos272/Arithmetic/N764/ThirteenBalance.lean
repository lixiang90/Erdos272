module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows13to13 : List Row :=
  [mark 12 3 5,mark 13 3 6,mark 14 3 8,mark 15 3 14,
   mark 16 3 6,mark 17 3 16,mark 18 2 4,mark 18 3 5,
   mark 19 2 10,mark 20 2 10,mark 21 2 18,mark 22 2 9,
   mark 23 2 19,mark 24 2 10,mark 25 2 18,mark 26 2 12,
   mark 27 2 20,mark 28 2 10,mark 29 2 32,mark 30 2 1,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 1 7,mark 37 2 36,
   mark 38 1 5,mark 38 2 11,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 30,mark 50 1 24,mark 51 1 50,mark 52 1 18,
   mark 53 1 38,mark 54 1 24,mark 55 1 34,mark 56 1 28,
   mark 57 1 56,mark 58 1 16,mark 59 1 58,mark 60 1 30,
   mark 61 1 34,mark 62 1 32,mark 63 1 46,mark 64 1 20,
   mark 65 1 64,mark 66 1 32,mark 67 1 42,mark 68 1 18,
   pin 225 5 587]
private def layer13to13 : List Row :=
  []
private theorem part13to13 : Slice ChainPanel.latest 13 13 8 764 774 :=
  slices ChainPanel.latest (h:=2021) (ρ:=16) rows13to13 layer13to13 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68]
    12 8 [1006,1344,1412,1416] [12,13] [765,768,770,773,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68] (by decide +kernel) (by apply splitCells 49 [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 768 [765,768] [770,773,774] (by decide +kernel) (by apply splitCrowded 770 [770] [773,774] <;> decide +kernel))

private def rows13to14 : List Row :=
  [mark 13 3 6,mark 14 3 8,mark 15 3 12,mark 16 3 8,
   mark 17 3 16,mark 18 3 5,mark 19 3 13,mark 20 3 10,
   mark 21 3 13,mark 22 3 9,mark 23 2 14,mark 23 3 9,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 1 7,mark 34 2 15,mark 35 1 3,mark 35 2 3,
   mark 39 2 26,mark 42 1 20,mark 47 1 40,mark 52 1 18,
   mark 59 1 34,mark 62 1 32,mark 63 1 46,mark 64 1 20,
   mark 65 1 64,mark 68 1 24,pin 225 5 535]
private def layer13to14 : List Row :=
  [mark 24 2 5,mark 25 2 20,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 35 2 26,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 1 12,mark 40 2 12,mark 41 1 32,
   mark 41 2 8,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 48 1 20,mark 49 1 30,mark 50 1 24,
   mark 51 1 50,mark 53 1 38,mark 54 1 24,mark 55 1 34,
   mark 56 1 28,mark 57 1 56,mark 58 1 16,mark 59 1 25,
   mark 60 1 30,mark 61 1 34,mark 66 1 32,mark 67 1 42,
   mark 69 1 41]
private theorem part13to14 : Slice ChainPanel.latest 13 14 12 764 774 :=
  slices ChainPanel.latest (h:=2021) (ρ:=21) rows13to14 layer13to14 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69]
    13 12 [335] [12,13] [766,769,772,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 50 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 769 [766,769] [772,774] <;> decide +kernel)

theorem band13 : FiniteCuts19227.Band 13 13 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part13to13 part13to14

end JSP233.BalanceWindow
