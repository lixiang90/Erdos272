module

public import Erdos272.Certificates.N6500.RowBands

@[expose] public section
namespace JSP233.RowWindow
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows31 : List Row :=
  [mark 100 1 325,mark 225 1 2300,mark 80 2 147,mark 90 2 500,
   mark 100 2 228,mark 70 3 107,mark 75 3 236,mark 80 3 76,
   mark 65 4 192,mark 70 4 60,mark 60 5 47,mark 65 5 21,
   mark 60 6 18,pin 30 6 43,pin 35 6 108,pin 40 6 97,
   pin 45 5 131,pin 50 5 143,pin 55 5 165,pin 60 5 88]
theorem band31 : FiniteCuts19227.Band 31 31 6500 6999 :=
  bands (h:=5250) rows31 [18,19,21,22,23,24,25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [6520,6544,6572,6604,6641,6688,6741,6800,6864,6934,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows32 : List Row :=
  [mark 100 1 325,mark 225 1 2300,mark 80 2 147,mark 90 2 500,
   mark 100 2 228,mark 70 3 116,mark 75 3 236,mark 80 3 76,
   mark 65 4 193,mark 70 4 51,mark 60 5 83,mark 65 5 20,
   mark 60 6 9,pin 30 6 33,pin 35 6 108,pin 40 6 97,
   pin 45 6 131,pin 50 5 143,pin 55 5 165,pin 60 5 62]
theorem band32 : FiniteCuts19227.Band 32 32 6500 6999 :=
  bands (h:=5250) rows32 [19,21,23,24,25,26,27,28,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [6524,6552,6588,6630,6678,6732,6796,6867,6944,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows33 : List Row :=
  [mark 100 1 325,mark 225 1 2300,mark 80 2 147,mark 90 2 500,
   mark 100 2 228,mark 70 3 105,mark 75 3 236,mark 80 3 76,
   mark 65 4 191,mark 70 4 62,mark 60 5 107,mark 65 5 23,
   mark 60 6 42,mark 60 7 5,pin 30 7 12,pin 35 7 108,
   pin 40 6 97,pin 45 6 131,pin 50 6 143,pin 55 5 165]
theorem band33 : FiniteCuts19227.Band 33 33 6500 6999 :=
  bands (h:=5250) rows33 [19,21,22,23,24,25,26,27,28,29,35,40,45,50,55,60,65,70,75,80,90,100]
    [6532,6573,6620,6675,6737,6815,6900,6992,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.RowWindow
