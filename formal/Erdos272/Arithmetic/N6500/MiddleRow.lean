module

public import Erdos272.Certificates.N6500.RowBands

@[expose] public section
namespace JSP233.RowWindow
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows28 : List Row :=
  [mark 100 1 314,mark 225 1 2300,mark 80 2 116,mark 90 2 500,
   mark 100 2 239,mark 70 3 20,mark 75 3 236,mark 80 3 107,
   mark 70 4 77,pin 30 5 62,pin 35 5 108,pin 40 5 97,
   pin 45 4 131,pin 50 4 143,pin 55 4 165,pin 60 4 152,
   pin 65 3 213,pin 70 3 69]
theorem band28 : FiniteCuts19227.Band 28 28 6500 6999 :=
  bands (h:=5250) rows28 [17,20,22,23,24,25,26,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [6525,6552,6580,6620,6668,6720,6782,6846,6916,6993,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows29 : List Row :=
  [mark 100 1 325,mark 225 1 2300,mark 80 2 136,mark 90 2 500,
   mark 100 2 228,mark 70 3 95,mark 75 3 236,mark 80 3 87,
   mark 65 4 67,mark 70 4 72,mark 65 5 4,pin 30 5 62,
   pin 35 5 108,pin 40 5 97,pin 45 5 131,pin 50 4 143,
   pin 55 4 165,pin 60 4 152,pin 65 4 144]
theorem band29 : FiniteCuts19227.Band 29 29 6500 6999 :=
  bands (h:=5250) rows29 [17,19,21,22,23,24,25,26,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [6516,6539,6566,6600,6636,6678,6726,6780,6840,6908,6983,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 100 1 325,mark 225 1 2300,mark 80 2 138,mark 90 2 500,
   mark 100 2 228,mark 70 3 106,mark 75 3 236,mark 80 3 85,
   mark 65 4 152,mark 70 4 61,mark 65 5 62,pin 30 6 44,
   pin 30 7 9,pin 35 6 108,pin 40 5 97,pin 45 5 131,
   pin 50 5 143,pin 55 5 165,pin 60 4 152]
theorem band30 : FiniteCuts19227.Band 30 30 6500 6999 :=
  bands (h:=5250) rows30 [18,19,21,22,23,24,25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [6515,6532,6552,6578,6606,6640,6680,6722,6770,6825,6888,6956,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.RowWindow
