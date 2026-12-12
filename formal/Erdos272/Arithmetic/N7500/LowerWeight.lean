module

public import Erdos272.Certificates.N7500.WeightBands

@[expose] public section
namespace JSP233.WeightWindow
open WeightWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows26 : List Row :=
  [mark 225 1 3025,mark 90 2 175,mark 100 2 514,mark 225 2 307,
   mark 80 3 147,mark 90 3 287,mark 80 4 65,pin 30 5 58,
   pin 30 8 44,pin 35 5 89,pin 40 4 102,pin 45 4 116,
   pin 50 4 129,pin 55 4 143,pin 60 4 156,pin 65 4 170,
   pin 70 3 39,pin 70 4 144,pin 75 3 196]
theorem band26 : FiniteCuts19227.Band 26 26 7500 7999 :=
  bands (h:=6050) rows26 [18,19,20,21,22,23,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7549,7612,7680,7754,7838,7932,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows27 : List Row :=
  [mark 225 1 3025,mark 90 2 175,mark 100 2 514,mark 225 2 307,
   mark 80 3 123,mark 90 3 287,mark 80 4 89,pin 30 5 47,
   pin 30 8 42,pin 35 5 89,pin 40 5 102,pin 45 4 116,
   pin 50 4 129,pin 55 4 143,pin 60 4 156,pin 65 4 170,
   pin 70 3 131,pin 70 4 52,pin 75 3 196]
theorem band27 : FiniteCuts19227.Band 27 27 7500 7999 :=
  bands (h:=6050) rows27 [19,21,22,23,24,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7558,7628,7704,7791,7888,7992,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows28 : List Row :=
  [mark 225 1 3025,mark 90 2 175,mark 100 2 514,mark 225 2 307,
   mark 80 3 124,mark 90 3 287,mark 80 4 87,pin 30 6 4,
   pin 30 8 72,pin 35 5 89,pin 40 5 102,pin 45 4 116,
   pin 50 4 129,pin 55 4 143,pin 60 4 156,pin 65 4 170,
   pin 70 3 126,pin 70 4 57,pin 75 3 196]
theorem band28 : FiniteCuts19227.Band 28 28 7500 7999 :=
  bands (h:=6050) rows28 [20,22,23,24,25,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7548,7608,7680,7760,7848,7949,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows29 : List Row :=
  [mark 225 1 3025,mark 90 2 174,mark 100 2 514,mark 225 2 307,
   mark 80 3 175,mark 90 3 288,mark 75 4 79,mark 80 4 37,
   pin 30 5 8,pin 30 8 54,pin 35 5 89,pin 40 5 102,
   pin 45 5 116,pin 50 4 129,pin 55 4 143,pin 60 4 156,
   pin 65 4 170,pin 70 4 183,pin 75 3 117]
theorem band29 : FiniteCuts19227.Band 29 29 7500 7999 :=
  bands (h:=6050) rows29 [20,22,23,24,25,26,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7544,7596,7656,7725,7803,7896,7996,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.WeightWindow
