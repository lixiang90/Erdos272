module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows16to16 : List Row :=
  [mark 15 4 12,mark 16 4 8,mark 17 4 16,mark 18 4 5,
   mark 19 3 7,mark 19 4 5,mark 20 3 10,mark 21 3 13,
   mark 22 3 9,mark 23 3 24,mark 24 3 5,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 1 4,mark 28 3 10,
   mark 29 2 21,mark 29 3 13,mark 30 1 4,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 1 3,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 40,
   mark 48 1 20,mark 49 1 30,mark 50 1 24,mark 51 1 50,
   mark 55 1 34,mark 57 1 56,mark 60 1 30,mark 61 1 2,
   mark 62 1 32,mark 63 1 46,mark 65 1 64,mark 66 1 19,
   pin 225 5 344]
private def layer16to16 : List Row :=
  [mark 39 1 4,mark 42 1 19,mark 44 1 22,mark 52 1 18,
   mark 53 1 38,mark 54 1 24,mark 56 1 28,mark 58 1 16,
   mark 59 1 58,mark 61 1 32,mark 64 1 20]
private theorem part16to16 : Slice ChainPanel.latest 16 16 11 764 774 :=
  slices ChainPanel.latest (h:=1722) (ρ:=33) rows16to16 layer16to16 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66]
    15 11 [581,1141,1288,1344] [10,12,13,14,16] [765,768,770,773,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66] (by decide +kernel) (by apply splitCells 49 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 768 [765,768] [770,773,774] (by decide +kernel) (by apply splitCrowded 770 [770] [773,774] <;> decide +kernel))

private def rows16to17 : List Row :=
  [mark 16 4 8,mark 17 4 16,mark 18 4 8,mark 19 4 10,
   mark 20 4 10,mark 21 4 15,mark 23 3 9,mark 24 3 11,
   mark 26 3 12,mark 27 3 21,mark 28 3 10,mark 29 2 12,
   mark 29 3 18,mark 30 1 2,mark 30 2 2,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 1 3,
   mark 36 2 6,mark 38 2 7,mark 39 1 12,mark 39 2 26,
   mark 43 1 22,mark 46 1 16,mark 48 1 20,mark 49 1 4,
   mark 50 1 24,mark 54 1 24,mark 62 1 32,mark 63 1 46,
   mark 64 1 20,mark 65 1 5,pin 225 5 288]
private def layer16to17 : List Row :=
  [mark 21 3 4,mark 22 3 9,mark 23 3 10,mark 25 3 17,
   mark 35 2 28,mark 37 2 36,mark 38 2 11,mark 40 2 12,
   mark 41 2 40,mark 42 1 20,mark 44 1 22,mark 45 1 44,
   mark 47 1 40,mark 49 1 26,mark 51 1 50,mark 52 1 18,
   mark 53 1 38,mark 55 1 34,mark 56 1 28,mark 57 1 56,
   mark 58 1 16,mark 59 1 58,mark 60 1 30,mark 61 1 34]
private theorem part16to17 : Slice ChainPanel.latest 16 17 15 764 774 :=
  slices ChainPanel.latest (h:=1592) (ρ:=37) rows16to17 layer16to17 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65]
    16 15 [278] [12,15,16] [764,765,766,768,770,772,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65] (by decide +kernel) (by apply splitCells 48 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 766 [764,765,766] [768,770,772,774] (by apply splitCrowded 764 [764] [765,766] <;> decide +kernel) (by apply splitCrowded 770 [768,770] [772,774] <;> decide +kernel))

theorem band16 : FiniteCuts19227.Band 16 16 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part16to16 part16to17

end JSP233.BalanceWindow
