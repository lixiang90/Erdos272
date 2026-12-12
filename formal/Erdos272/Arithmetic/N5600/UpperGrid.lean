module

public import Erdos272.Certificates.N5600.GridBands

@[expose] public section
namespace JSP233.GridWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows33 : List Row :=
  [mark 90 1 147,mark 100 1 553,mark 225 1 1550,mark 75 2 174,
   mark 80 2 223,mark 90 2 353,mark 65 3 114,mark 70 3 166,
   mark 75 3 62,mark 60 4 116,mark 65 4 99,mark 55 5 86,
   mark 60 5 36,mark 55 6 21,pin 35 6 108,pin 40 6 97,
   pin 45 6 131,pin 50 6 143,pin 55 5 60]
theorem band33 : FiniteCuts19227.Band 33 33 5600 5999 :=
  bands (h:=4500) rows33 [19,21,22,23,25,26,27,28,29,35,40,45,50,55,60,65,70,75,80,90,100]
    1506 746 [5644,5700,5768,5846,5928,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows34 : List Row :=
  [mark 90 1 147,mark 100 1 553,mark 225 1 1550,mark 75 2 144,
   mark 80 2 223,mark 90 2 353,mark 65 3 117,mark 70 3 166,
   mark 75 3 92,mark 60 4 96,mark 65 4 96,mark 55 5 84,
   mark 60 5 56,mark 55 6 47,mark 55 7 17,pin 35 7 78,
   pin 40 7 97,pin 45 6 131,pin 50 6 143,pin 55 6 19]
theorem band34 : FiniteCuts19227.Band 34 35 5600 5999 :=
  bands (h:=4500) rows34 [19,20,21,22,23,24,25,26,27,28,29,31,35,40,45,50,55,60,65,70,75,80,90,100]
    1668 665 [5610,5623,5640,5664,5685,5712,5742,5778,5818,5859,5912,5967,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows36 : List Row :=
  [mark 90 1 147,mark 100 1 553,mark 225 1 1550,mark 75 2 174,
   mark 80 2 223,mark 90 2 353,mark 65 3 147,mark 70 3 166,
   mark 75 3 62,mark 60 4 129,mark 65 4 66,mark 55 5 127,
   mark 60 5 23,mark 50 6 37,mark 55 6 38,mark 50 7 48,
   mark 50 8 7,pin 35 8 78,pin 40 8 97,pin 45 7 131,
   pin 50 7 54]
theorem band36 : FiniteCuts19227.Band 36 38 5600 5999 :=
  bands (h:=4500) rows36 [21,22,23,25,26,27,28,29,31,35,40,45,50,55,60,65,70,75,80,90,100]
    1907 537 [5613,5628,5652,5682,5713,5752,5798,5848,5904,5964,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.GridWindow
