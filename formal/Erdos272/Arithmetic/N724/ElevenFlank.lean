module

public import Erdos272.Certificates.N724.FlankBands

@[expose] public section
namespace JSP233.FlankWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows11to11 : List Row :=
  [mark 10 2 4,mark 11 2 10,mark 12 2 6,mark 13 2 6,
   mark 14 2 8,mark 15 2 12,mark 16 2 8,mark 17 2 16,
   mark 18 2 5,mark 19 2 13,mark 20 2 10,mark 21 2 13,
   mark 22 2 9,mark 23 2 24,mark 24 1 3,mark 24 2 5,
   mark 25 2 20,mark 26 1 1,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 25,mark 44 1 303,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 30,mark 50 1 24,mark 51 1 50,mark 52 1 18,
   mark 53 1 38,mark 54 1 24,mark 55 1 34,mark 56 1 28,
   mark 57 1 56,mark 58 1 16,mark 59 1 58,mark 60 1 30,
   mark 61 1 34,mark 62 1 32,mark 63 1 46,mark 64 1 20,
   mark 65 1 26,pin 225 5 723]
private def layer11to11 : List Row :=
  []
private theorem part11to11 : Slice FlankPanel.latest 11 11 6 724 735 :=
  slices FlankPanel.latest (h:=2021) (ρ:=10) rows11to11 layer11to11 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65]
    10 6 [1009,1280,1284,1288] [11] [729,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 28 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] [28,29,31,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65] (by decide +kernel) (by apply splitCells 53 [28,29,31,44,45,46,47,48,49,50,51,52] [53,54,55,56,57,58,59,60,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows11to12 : List Row :=
  [mark 11 2 9,mark 12 2 6,mark 13 2 6,mark 16 2 8,
   mark 17 2 18,mark 18 2 3,mark 20 2 10,mark 21 2 11,
   mark 22 2 9,mark 24 2 4,mark 25 2 20,mark 26 2 7,
   mark 27 2 19,mark 28 2 10,mark 29 2 33,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 15,mark 39 1 119,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 45 1 44,mark 48 1 20,mark 51 1 50,mark 52 1 3,
   mark 57 1 56,mark 64 1 20,mark 65 1 64,pin 225 5 653]
private def layer11to12 : List Row :=
  [mark 14 2 8,mark 15 2 10,mark 19 2 15,mark 23 2 25,
   mark 24 1 4,mark 26 2 5,mark 31 2 30,mark 44 1 22,
   mark 46 1 16,mark 47 1 40,mark 49 1 30,mark 50 1 24,
   mark 52 1 15,mark 53 1 38,mark 54 1 24,mark 55 1 34,
   mark 56 1 28,mark 58 1 16,mark 59 1 58,mark 60 1 30,
   mark 61 1 34,mark 62 1 32,mark 63 1 46,mark 66 1 27]
private theorem part11to12 : Slice FlankPanel.latest 11 12 10 724 735 :=
  slices FlankPanel.latest (h:=2021) (ρ:=15) rows11to12 layer11to12 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66]
    11 10 [489] [11] [728,733,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 28 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] [28,29,31,32,33,34,35,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66] (by decide +kernel) (by apply splitCells 49 [28,29,31,32,33,34,35,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 728 [728] [733,735] <;> decide +kernel)

theorem band11 : FiniteCuts19227.Band 11 11 724 735 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part11to11 part11to12

end JSP233.FlankWindow
