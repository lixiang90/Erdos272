module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows29to29 : List Row :=
  [mark 27 4 18,mark 28 4 10,mark 29 3 32,mark 29 4 1,
   mark 31 2 7,mark 31 3 24,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 1 3,mark 38 2 14,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 17,pin 225 5 29]
private def layer29to29 : List Row :=
  []
private theorem part29to29 : Slice ChainPanel.latest 29 29 24 775 799 :=
  slices ChainPanel.latest (h:=911) (ρ:=0) rows29to29 layer29to29 [18,21,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    28 24 [455,607,683,716] [29] [780,787,795,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 39 [18,21,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38] [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows29to30 : List Row :=
  [mark 28 5 3,pin 225 5 25]
private def layer29to30 : List Row :=
  [mark 27 5 2,mark 28 4 6,mark 28 5 1,mark 29 4 33,
   mark 31 3 28,mark 31 4 3,mark 32 3 16,mark 33 2 2,
   mark 33 3 17,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 1 39,mark 41 2 9,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 16]
private theorem part29to30 : Slice ChainPanel.latest 29 30 28 775 799 :=
  slices ChainPanel.latest (h:=1003) (ρ:=0) rows29to30 layer29to30 [19,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    29 28 [33] [29] [799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 40 [19,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39] [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band29 : FiniteCuts19227.Band 29 29 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part29to29 part29to30

end JSP233.OffsetWindow
