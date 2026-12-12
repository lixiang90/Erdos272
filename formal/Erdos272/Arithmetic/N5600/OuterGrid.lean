module

public import Erdos272.Certificates.N5600.GridBands

@[expose] public section
namespace JSP233.GridWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows39 : List Row :=
  [mark 90 1 147,mark 100 1 553,mark 225 1 1550,mark 75 2 174,
   mark 80 2 223,mark 90 2 353,mark 65 3 147,mark 70 3 166,
   mark 75 3 62,mark 60 4 145,mark 65 4 66,mark 55 5 124,
   mark 60 5 8,mark 50 6 50,mark 55 6 42,mark 50 7 51,
   mark 45 8 20,mark 50 8 44,mark 45 10 8,pin 35 10 29,
   pin 40 9 67,pin 40 10 31,pin 45 9 104]
theorem band39 : FiniteCuts19227.Band 39 43 5600 5999 :=
  bands (h:=4500) rows39 [23,24,25,26,27,28,29,31,32,33,34,35,40,45,50,55,60,65,70,75,80,90,100]
    2240 377 [5664,5742,5835,5940,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows44 : List Row :=
  [mark 90 1 146,mark 100 1 553,mark 225 1 1550,mark 75 2 125,
   mark 80 2 223,mark 90 2 354,mark 65 3 98,mark 70 3 166,
   mark 75 3 111,mark 60 4 110,mark 65 4 115,mark 55 5 91,
   mark 60 5 42,mark 55 6 72,mark 50 7 72,mark 55 7 3,
   mark 50 8 35,mark 50 9 35,mark 45 10 20,mark 50 10 2,
   mark 45 11 2,pin 40 11 38,pin 45 11 61]
theorem band44 : FiniteCuts19227.Band 44 52 5600 5999 :=
  bands (h:=4500) rows44 [25,26,27,28,29,31,32,33,34,35,36,37,38,40,41,45,50,55,60,65,70,75,80,90,100]
    2877 180 [5976,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows53 : List Row :=
  [mark 90 1 115,mark 100 1 553,mark 225 1 1550,mark 75 2 127,
   mark 80 2 223,mark 90 2 385,mark 65 3 54,mark 70 3 166,
   mark 75 3 109,mark 60 4 58,mark 65 4 159,mark 55 5 3,
   mark 60 5 94,mark 55 6 87,mark 55 7 44]
theorem band53 : FiniteCuts19227.Band 53 67 5600 5999 :=
  bands (h:=4500) rows53 [34,39,43,44,45,46,47,48,49,50,51,55,60,65,70,75,80,90,100]
    4500 0 [5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.GridWindow
