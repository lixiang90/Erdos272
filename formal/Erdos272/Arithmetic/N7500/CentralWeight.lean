module

public import Erdos272.Certificates.N7500.WeightBands

@[expose] public section
namespace JSP233.WeightWindow
open WeightWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows34 : List Row :=
  [mark 225 1 3025,mark 90 2 188,mark 100 2 514,mark 225 2 307,
   mark 75 3 20,mark 80 3 211,mark 90 3 274,mark 70 4 114,
   mark 75 4 177,mark 65 5 118,mark 70 5 69,mark 65 6 53,
   pin 30 9 20,pin 35 9 89,pin 40 7 10,pin 40 8 92,
   pin 45 6 116,pin 50 6 129,pin 55 6 143,pin 60 6 156]
theorem band34 : FiniteCuts19227.Band 34 34 7500 7999 :=
  bands (h:=6050) rows34 [20,25,26,27,28,29,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7542,7590,7648,7720,7803,7897,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows35 : List Row :=
  [mark 225 1 3025,mark 90 2 188,mark 100 2 514,mark 225 2 307,
   mark 75 3 20,mark 80 3 211,mark 90 3 274,mark 70 4 126,
   mark 75 4 177,mark 65 5 129,mark 70 5 57,mark 60 6 31,
   mark 65 6 42,pin 30 10 16,pin 35 7 6,pin 35 10 83,
   pin 40 7 102,pin 45 7 116,pin 50 6 129,pin 55 6 143,
   pin 60 6 125]
theorem band35 : FiniteCuts19227.Band 35 35 7500 7999 :=
  bands (h:=6050) rows35 [20,25,27,28,29,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7557,7623,7700,7792,7896,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows36 : List Row :=
  [mark 225 1 3025,mark 90 2 188,mark 100 2 514,mark 225 2 307,
   mark 75 3 20,mark 80 3 211,mark 90 3 274,mark 70 4 109,
   mark 75 4 177,mark 65 5 112,mark 70 5 74,mark 60 6 32,
   mark 65 6 59,pin 35 10 53,pin 35 11 19,pin 40 7 46,
   pin 40 8 56,pin 45 7 116,pin 50 7 129,pin 55 6 143,
   pin 60 6 125]
theorem band36 : FiniteCuts19227.Band 36 36 7500 7999 :=
  bands (h:=6050) rows36 [20,25,28,29,30,31,35,40,45,50,55,60,65,70,75,80,90,100]
    [7560,7636,7722,7830,7950,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List Row :=
  [mark 225 1 3025,mark 90 2 188,mark 100 2 514,mark 225 2 307,
   mark 75 3 20,mark 80 3 211,mark 90 3 274,mark 70 4 126,
   mark 75 4 177,mark 65 5 128,mark 70 5 57,mark 60 6 76,
   mark 65 6 43,mark 60 7 8,mark 60 8 1,pin 35 8 72,
   pin 40 8 102,pin 45 8 116,pin 50 7 129,pin 55 7 143,
   pin 60 6 73]
theorem band37 : FiniteCuts19227.Band 37 37 7500 7999 :=
  bands (h:=6050) rows37 [25,29,30,31,35,40,45,50,55,60,65,70,75,80,90,100]
    [7567,7656,7759,7877,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.WeightWindow
