module

public import Erdos272.Certificates.N6500.RowBands

@[expose] public section
namespace JSP233.RowWindow
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows34 : List Row :=
  [mark 100 1 325,mark 225 1 2300,mark 80 2 147,mark 90 2 500,
   mark 100 2 228,mark 70 3 126,mark 75 3 236,mark 80 3 76,
   mark 65 4 189,mark 70 4 41,mark 60 5 141,mark 65 5 24,
   mark 55 6 41,mark 60 6 11,mark 55 7 17,pin 35 7 108,
   pin 40 7 97,pin 45 6 131,pin 50 6 143,pin 55 6 109]
theorem band34 : FiniteCuts19227.Band 34 34 6500 6999 :=
  bands (h:=5250) rows34 [19,20,21,22,23,24,25,26,27,28,29,35,40,45,50,55,60,65,70,75,80,90,100]
    [6547,6608,6679,6760,6852,6956,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows35 : List Row :=
  [mark 100 1 325,mark 225 1 2300,mark 80 2 147,mark 90 2 500,
   mark 100 2 228,mark 70 3 126,mark 75 3 236,mark 80 3 76,
   mark 60 4 9,mark 65 4 213,mark 70 4 41,mark 60 5 142,
   mark 55 6 86,mark 60 6 1,mark 55 7 12,mark 55 8 11,
   pin 35 7 108,pin 40 7 97,pin 45 7 131,pin 50 6 143,
   pin 55 6 58]
theorem band35 : FiniteCuts19227.Band 35 35 6500 6999 :=
  bands (h:=5250) rows35 [20,21,22,23,24,25,26,27,28,29,35,40,45,50,55,60,65,70,75,80,90,100]
    [6566,6643,6735,6842,6963,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows36 : List Row :=
  [mark 100 1 325,mark 225 1 2300,mark 80 2 147,mark 90 2 500,
   mark 100 2 228,mark 70 3 126,mark 75 3 236,mark 80 3 76,
   mark 65 4 192,mark 70 4 41,mark 55 5 2,mark 60 5 152,
   mark 65 5 21,mark 55 6 92,mark 55 7 48,mark 55 8 7,
   pin 35 8 78,pin 40 8 97,pin 45 7 131,pin 50 7 143,
   pin 55 7 18]
theorem band36 : FiniteCuts19227.Band 36 37 6500 6999 :=
  bands (h:=5250) rows36 [21,22,23,25,26,27,28,29,31,35,40,45,50,55,60,65,70,75,80,90,100]
    [6528,6564,6608,6660,6720,6793,6876,6968,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows38 : List Row :=
  [mark 100 1 325,mark 225 1 2300,mark 80 2 147,mark 90 2 500,
   mark 100 2 228,mark 70 3 126,mark 75 3 236,mark 80 3 76,
   mark 60 4 9,mark 65 4 213,mark 70 4 41,mark 55 5 16,
   mark 60 5 143,mark 55 6 95,mark 50 7 27,mark 55 7 54,
   mark 50 8 5,mark 50 9 5,pin 35 9 62,pin 40 8 97,
   pin 45 8 131,pin 50 7 108]
theorem band38 : FiniteCuts19227.Band 38 39 6500 6999 :=
  bands (h:=5250) rows38 [22,23,25,26,27,28,29,31,32,35,40,45,50,55,60,65,70,75,80,90,100]
    [6594,6708,6846,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.RowWindow
