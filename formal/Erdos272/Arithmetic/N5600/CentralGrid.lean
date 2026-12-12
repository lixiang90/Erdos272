module

public import Erdos272.Certificates.N5600.GridBands

@[expose] public section
namespace JSP233.GridWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows30 : List Row :=
  [mark 90 1 137,mark 100 1 553,mark 225 1 1550,mark 75 2 145,
   mark 80 2 223,mark 90 2 363,mark 65 3 107,mark 70 3 166,
   mark 75 3 91,mark 60 4 93,mark 65 4 106,mark 60 5 28,
   pin 30 5 33,pin 35 5 108,pin 40 5 97,pin 45 5 131,
   pin 50 5 143,pin 55 5 165,pin 60 4 32]
theorem band30 : FiniteCuts19227.Band 30 30 5600 5999 :=
  bands (h:=4500) rows30 [18,19,21,22,23,24,25,26,27,28,30,35,40,45,50,55,60,65,70,75,80,90,100]
    1319 930 [5615,5632,5655,5681,5710,5742,5778,5824,5875,5928,5984,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows31 : List Row :=
  [mark 90 1 137,mark 100 1 553,mark 225 1 1550,mark 75 2 154,
   mark 80 2 223,mark 90 2 364,mark 65 3 108,mark 70 3 166,
   mark 75 3 83,mark 60 4 109,mark 65 4 106,mark 60 5 44,
   mark 50 6 18,pin 30 6 23,pin 35 6 108,pin 40 5 97,
   pin 45 5 131,pin 50 5 125,pin 55 5 165]
theorem band31 : FiniteCuts19227.Band 31 31 5600 5999 :=
  bands (h:=4500) rows31 [18,19,21,22,23,24,25,26,27,28,29,35,40,45,50,55,60,65,70,75,80,90,100]
    1385 861 [5618,5643,5671,5706,5745,5790,5838,5890,5945,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows32 : List Row :=
  [mark 90 1 147,mark 100 1 553,mark 225 1 1550,mark 75 2 141,
   mark 80 2 223,mark 90 2 353,mark 65 3 104,mark 70 3 166,
   mark 75 3 95,mark 60 4 97,mark 65 4 109,mark 55 5 41,
   mark 60 5 55,mark 50 6 9,pin 35 6 108,pin 40 6 97,
   pin 45 6 131,pin 50 5 135,pin 55 5 125]
theorem band32 : FiniteCuts19227.Band 32 32 5600 5999 :=
  bands (h:=4500) rows32 [19,21,23,24,25,26,27,28,29,35,40,45,50,55,60,65,70,75,80,90,100]
    1438 810 [5628,5664,5708,5758,5814,5880,5950,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.GridWindow
