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

private def rows28to28 : List Row :=
  [mark 41 1 47,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 7,mark 33 2 6,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 1,mark 29 3 29,
   mark 31 3 22,mark 32 3 16,mark 33 3 13,mark 27 4 10,
   mark 28 4 10,mark 29 4 5,mark 26 5 11,mark 31 5 9,
   mark 27 6 9,pin 225 5 32]
private def layer28to28 : List Row :=
  []
private theorem part28to28 : Slice ChainPanel.latest 28 28 23 850 899 :=
  slices ChainPanel.latest (h:=1001) rows28to28 layer28to28 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    27 23 [498,665,749,799] [28] [854,860,866,873,880,888,897,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 38 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37] [38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide +kernel) (by apply splitCells 48 [38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows28to29 : List Row :=
  [mark 38 2 11,mark 41 2 8,mark 27 4 11,mark 29 6 1,
   pin 225 5 25]
private def layer28to29 : List Row :=
  [mark 41 1 40,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 14,mark 33 2 8,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 6,
   mark 39 2 26,mark 40 2 12,mark 29 3 24,mark 31 3 13,
   mark 32 3 16,mark 33 3 11,mark 27 4 4,mark 28 4 10,
   mark 29 4 8,mark 31 5 18,mark 27 6 4]
private theorem part28to29 : Slice ChainPanel.latest 28 29 27 850 899 :=
  slices ChainPanel.latest (h:=1001) rows28to29 layer28to29 [17,19,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    28 27 [60] [28] [880,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 39 [17,19,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38] [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band28 : FiniteCuts19227.Band 28 28 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part28to28 part28to29

end JSP233.ChainWindow
