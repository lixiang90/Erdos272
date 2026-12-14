module

public import Erdos272.Certificates.N724.FlankBands

@[expose] public section
namespace JSP233.FlankWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows14to14 : List Row :=
  [mark 13 3 6,mark 14 3 8,mark 15 3 11,mark 16 3 8,
   mark 17 3 17,mark 18 3 4,mark 19 3 14,mark 20 3 10,
   mark 21 3 12,mark 22 3 9,mark 23 3 25,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 31 2 30,mark 32 1 8,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 1 7,mark 39 2 26,
   mark 40 2 12,mark 41 2 45,mark 42 1 20,mark 43 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 49 1 30,
   mark 50 1 24,mark 51 1 50,mark 52 1 18,mark 53 1 5,
   mark 54 1 24,mark 55 1 34,mark 56 1 28,mark 57 1 56,
   mark 58 1 16,mark 60 1 30,mark 61 1 34,mark 63 1 46,
   mark 64 1 20,mark 65 1 64,mark 67 1 42,mark 68 1 24,
   mark 69 1 61,pin 225 5 459]
private def layer14to14 : List Row :=
  [mark 35 1 3,mark 44 1 22,mark 48 1 20,mark 53 1 34,
   mark 59 1 58,mark 62 1 32,mark 66 1 32]
private theorem part14to14 : Slice FlankPanel.latest 14 14 9 724 735 :=
  slices FlankPanel.latest (h:=1944) (ρ:=0) rows14to14 layer14to14 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69]
    13 9 [769,1292,1455,1463] [10,14] [726,728,731,734,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 50 [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 728 [726,728] [731,734,735] (by decide +kernel) (by apply splitCrowded 731 [731] [734,735] <;> decide +kernel))

private def rows14to15 : List Row :=
  [mark 28 2 3,mark 29 1 1,mark 30 1 4,mark 34 2 15,
   pin 225 5 406]
private def layer14to15 : List Row :=
  [mark 14 3 7,mark 15 3 14,mark 16 3 6,mark 17 3 16,
   mark 18 3 8,mark 19 3 10,mark 20 3 10,mark 21 3 16,
   mark 22 3 9,mark 23 3 21,mark 24 3 8,mark 25 2 13,
   mark 25 3 7,mark 26 2 11,mark 27 2 19,mark 28 2 7,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 35 1 3,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 1 12,mark 39 2 26,mark 40 1 3,
   mark 40 2 10,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 40,
   mark 48 1 20,mark 49 1 30,mark 50 1 24,mark 51 1 50,
   mark 52 1 18,mark 53 1 38,mark 54 1 24,mark 55 1 34,
   mark 56 1 28,mark 57 1 56,mark 58 1 16,mark 59 1 58,
   mark 60 1 30,mark 61 1 34,mark 62 1 32,mark 63 1 46,
   mark 64 1 20,mark 65 1 46]
private theorem part14to15 : Slice FlankPanel.latest 14 15 13 724 735 :=
  slices FlankPanel.latest (h:=1742) (ρ:=28) rows14to15 layer14to15 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65]
    14 13 [40] [11,13,14] [726,730,734,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65] (by decide +kernel) (by apply splitCells 48 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 730 [726,730] [734,735] <;> decide +kernel)

theorem band14 : FiniteCuts19227.Band 14 14 724 735 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part14to14 part14to15

end JSP233.FlankWindow
