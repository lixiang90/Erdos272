module

public import Erdos272.Certificates.N850.ChainTariff

@[expose] public section
namespace JSP233.ChainWindow
open ReachWindow (Slice slices combine splitCrowded)
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows16to16 : List Row :=
  [mark 37 1 22,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 49 1 46,mark 52 1 22,mark 53 1 31,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 24 2 1,mark 25 2 20,
   mark 26 2 11,mark 27 2 19,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 14,mark 14 3 5,
   mark 15 3 7,mark 16 3 8,mark 17 3 18,mark 18 3 3,
   mark 19 3 19,mark 20 3 6,mark 21 3 11,mark 22 3 9,
   mark 23 3 25,mark 24 3 4,pin 225 5 309]
private def layer16to16 : List Row :=
  [mark 42 1 1,mark 47 1 53,mark 48 1 8,mark 50 1 15,
   mark 51 1 32,mark 53 1 30,mark 61 1 31]
private theorem part16to16 : Slice ChainPanel.latest 16 16 11 850 899 :=
  slices ChainPanel.latest (h:=1399) rows16to16 layer16to16 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    15 11 [528,932,1049,1060] [11,14,16] [852,856,860,864,869,874,880,886,892,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 47 [32,33,34,35,36,37,38,39,40,41,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 869 [852,856,860,864,869] [874,880,886,892,899] (by exact splitCrowded 856 [852,856] [860,864,869] (by decide +kernel) (by apply splitCrowded 860 [860] [864,869] <;> decide +kernel)) (by exact splitCrowded 880 [874,880] [886,892,899] (by decide +kernel) (by apply splitCrowded 886 [886] [892,899] <;> decide +kernel)))

private def rows16to17 : List Row :=
  [mark 50 1 1,mark 57 1 35,mark 27 2 13,mark 15 4 7,
   pin 225 5 289]
private def layer16to17 : List Row :=
  [mark 37 1 25,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 14,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 58 1 27,mark 59 1 70,mark 61 1 6,mark 24 2 2,
   mark 25 2 20,mark 26 2 11,mark 27 2 6,mark 28 2 10,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 12,
   mark 16 3 8,mark 17 3 18,mark 18 3 3,mark 19 3 19,
   mark 20 3 6,mark 21 3 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 2]
private theorem part16to17 : Slice ChainPanel.latest 16 17 15 850 899 :=
  slices ChainPanel.latest (h:=1354) rows16to17 layer16to17 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    16 15 [35] [13,15,16] [852,856,860,864,869,874,880,886,892,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 47 [33,34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 869 [852,856,860,864,869] [874,880,886,892,899] (by exact splitCrowded 856 [852,856] [860,864,869] (by decide +kernel) (by apply splitCrowded 860 [860] [864,869] <;> decide +kernel)) (by exact splitCrowded 880 [874,880] [886,892,899] (by decide +kernel) (by apply splitCrowded 886 [886] [892,899] <;> decide +kernel)))

theorem band16 : FiniteCuts19227.Band 16 16 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part16to16 part16to17

end JSP233.ChainWindow
