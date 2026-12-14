module

public import Erdos272.Certificates.N724.FlankBands

@[expose] public section
namespace JSP233.FlankWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20to20 : List Row :=
  [mark 19 4 10,mark 20 4 10,mark 21 4 19,mark 22 3 2,
   mark 22 4 7,mark 23 3 13,mark 24 3 11,mark 25 3 17,
   mark 26 3 12,mark 27 3 14,mark 32 2 8,mark 33 2 19,
   mark 34 2 15,mark 35 2 15,mark 36 1 18,mark 39 1 38,
   mark 41 1 40,mark 47 1 40,mark 48 1 20,mark 49 1 14,
   pin 225 5 132]
private def layer20to20 : List Row :=
  [mark 23 3 5,mark 27 2 6,mark 28 2 10,mark 29 2 31,
   mark 30 1 2,mark 30 2 2,mark 31 2 30,mark 32 2 9,
   mark 35 1 19,mark 37 1 22,mark 38 1 16,mark 40 1 12,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 49 1 16,mark 50 1 24,mark 51 1 17]
private theorem part20to20 : Slice FlankPanel.latest 20 20 15 724 735 :=
  slices FlankPanel.latest (h:=980) (ρ:=53) rows20to20 layer20to20 [11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]
    18 15 [231,383,631,779] [9,12,13,15,16,17,18,20] [724,725,726,728,729,730,732,734,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 32 [11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 728 [724,725,726,728] [729,730,732,734,735] (by exact splitCrowded 725 [724,725] [726,728] (by apply splitCrowded 724 [724] [725] <;> decide +kernel) (by apply splitCrowded 726 [726] [728] <;> decide +kernel)) (by exact splitCrowded 730 [729,730] [732,734,735] (by apply splitCrowded 729 [729] [730] <;> decide +kernel) (by exact splitCrowded 732 [732] [734,735] (by decide +kernel) (by apply splitCrowded 734 [734] [735] <;> decide +kernel))))

private def rows20to21 : List Row :=
  [mark 20 5 11,mark 22 4 2,mark 23 4 8,mark 26 3 2,
   mark 27 3 4,mark 33 2 22,mark 34 2 11,pin 225 5 96]
private def layer20to21 : List Row :=
  [mark 21 4 20,mark 22 4 6,mark 23 3 10,mark 24 3 12,
   mark 25 3 16,mark 26 3 10,mark 27 2 22,mark 28 2 8,
   mark 29 2 28,mark 30 2 8,mark 31 2 26,mark 32 2 16,
   mark 34 2 1,mark 35 1 34,mark 36 1 18,mark 37 1 22,
   mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 47 1 40,mark 48 1 7]
private theorem part20to21 : Slice FlankPanel.latest 20 21 19 724 735 :=
  slices FlankPanel.latest (h:=870) (ρ:=63) rows20to21 layer20to21 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48]
    20 19 [72] [14,18,19,20] [728,733,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 728 [728] [733,735] <;> decide +kernel)

theorem band20 : FiniteCuts19227.Band 20 20 724 735 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part20to20 part20to21

end JSP233.FlankWindow
