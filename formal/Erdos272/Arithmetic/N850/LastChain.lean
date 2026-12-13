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

private def rows27to27 : List Row :=
  [mark 39 1 6,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 23,mark 31 2 6,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 20,
   mark 28 3 1,mark 29 3 33,mark 31 3 25,mark 25 4 6,
   mark 26 4 7,mark 27 4 19,mark 28 4 9,mark 25 5 14,
   mark 26 6 4,pin 225 5 50]
private def layer27to27 : List Row :=
  []
private theorem part27to27 : Slice ChainPanel.latest 27 27 22 850 899 :=
  slices ChainPanel.latest (h:=1000) rows27to27 layer27to27 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    26 22 [499,666,750,800] [18,27] [853,857,861,866,872,878,884,891,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 37 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36] [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 866 [853,857,861,866] [872,878,884,891,899] <;> decide +kernel)

private def rows27to28 : List Row :=
  [mark 52 1 22,mark 53 1 60,mark 57 1 10,mark 58 1 8,
   mark 39 2 16,mark 40 2 12,mark 41 2 2,mark 31 3 14,
   mark 32 3 16,mark 26 5 7,mark 31 5 4,mark 27 6 6,
   mark 26 7 1,pin 225 5 30]
private def layer27to28 : List Row :=
  [mark 41 1 46,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 25,mark 33 2 5,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 10,mark 29 3 23,mark 31 3 12,
   mark 33 3 15,mark 27 4 13,mark 28 4 10,mark 29 4 2,
   mark 29 5 9,mark 26 6 4]
private theorem part27to28 : Slice ChainPanel.latest 27 28 26 850 899 :=
  slices ChainPanel.latest (h:=1000) rows27to28 layer27to28 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    27 26 [100] [27] [873,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 38 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37] [38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide +kernel) (by apply splitCells 48 [38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band27 : FiniteCuts19227.Band 27 27 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part27to27 part27to28

end JSP233.ChainWindow
