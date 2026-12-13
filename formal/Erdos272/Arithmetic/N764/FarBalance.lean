module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows29to29 : List Row :=
  [mark 27 4 18,mark 28 3 6,mark 28 4 5,mark 29 3 28,
   mark 30 3 5,mark 31 2 13,mark 31 3 15,mark 32 2 16,
   mark 33 2 20,mark 34 2 14,mark 35 1 3,mark 35 2 29,
   mark 36 2 6,mark 37 2 36,mark 38 1 15,mark 38 2 2,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 44,mark 46 1 16,
   mark 47 1 40,mark 48 1 20,mark 49 1 30,mark 50 1 24,
   mark 51 1 50,mark 52 1 18,mark 53 1 10,pin 225 5 28]
private def layer29to29 : List Row :=
  []
private theorem part29to29 : Slice ChainPanel.latest 29 29 24 764 774 :=
  slices ChainPanel.latest (h:=884) (ρ:=0) rows29to29 layer29to29 [19,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]
    28 24 [429,577,647,682] [29] [770,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 37 [19,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36] [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows29to30 : List Row :=
  [mark 28 5 3,mark 49 1 13,mark 50 1 24,mark 51 1 50,
   mark 52 1 18,mark 53 1 38,mark 54 1 24,mark 55 1 34,
   mark 56 1 28,mark 57 1 8,pin 225 5 25]
private def layer29to30 : List Row :=
  [mark 27 5 2,mark 28 4 6,mark 28 5 1,mark 29 4 33,
   mark 30 1 1,mark 31 3 28,mark 31 4 3,mark 32 3 16,
   mark 33 2 2,mark 33 3 17,mark 34 2 15,mark 35 1 3,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 1 12,mark 39 2 26,mark 40 2 12,mark 41 1 32,
   mark 41 2 9,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 18]
private theorem part29to30 : Slice ChainPanel.latest 29 30 28 764 774 :=
  slices ChainPanel.latest (h:=1003) (ρ:=0) rows29to30 layer29to30 [19,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    29 28 [230] [29] [774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 39 [19,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38] [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band29 : FiniteCuts19227.Band 29 29 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part29to29 part29to30

end JSP233.BalanceWindow
