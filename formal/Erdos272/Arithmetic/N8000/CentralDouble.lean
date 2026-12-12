module

public import Erdos272.Certificates.N8000.DoubleBands

@[expose] public section
namespace JSP233.DoubleWindow
open DoubleWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows36 : List Row :=
  [mark 225 1 3250,mark 90 2 38,mark 100 2 514,mark 225 2 532,
   mark 80 3 118,mark 90 3 424,mark 70 4 36,mark 75 4 196,
   mark 80 4 93,mark 65 5 54,mark 70 5 147,mark 65 6 108,
   mark 65 7 9,pin 35 10 55,pin 35 11 34,pin 40 8 102,
   pin 45 7 116,pin 50 7 129,pin 55 6 64,pin 55 7 79,
   pin 60 6 156]
theorem band36 : FiniteCuts19227.Band 36 36 8000 8499 :=
  bands (h:=6500) rows36 [25,28,29,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8088,8194,8328,8481,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List Row :=
  [mark 225 1 3250,mark 90 2 38,mark 100 2 514,mark 225 2 532,
   mark 80 3 118,mark 90 3 424,mark 70 4 36,mark 75 4 196,
   mark 80 4 93,mark 65 5 53,mark 70 5 147,mark 65 6 117,
   mark 65 7 1,mark 65 8 1,pin 35 8 72,pin 40 8 102,
   pin 45 7 48,pin 45 8 68,pin 50 7 129,pin 55 7 143,
   pin 60 6 156]
theorem band37 : FiniteCuts19227.Band 37 37 8000 8499 :=
  bands (h:=6500) rows37 [25,29,30,31,35,40,45,50,55,60,65,70,75,80,90,100]
    [8100,8225,8375,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows38 : List Row :=
  [mark 225 1 3250,mark 90 2 38,mark 100 2 514,mark 225 2 532,
   mark 80 3 118,mark 90 3 424,mark 70 4 36,mark 75 4 196,
   mark 80 4 93,mark 65 5 70,mark 70 5 147,mark 60 6 38,
   mark 65 6 101,mark 60 7 18,mark 60 8 45,mark 60 9 10,
   pin 35 9 72,pin 40 9 102,pin 45 8 116,pin 50 8 129,
   pin 55 7 143,pin 60 7 48]
theorem band38 : FiniteCuts19227.Band 38 39 8000 8499 :=
  bands (h:=6500) rows38 [25,30,31,35,40,45,50,55,60,65,70,75,80,90,100]
    [8028,8068,8116,8176,8246,8328,8428,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows40 : List Row :=
  [mark 225 1 3250,mark 90 2 38,mark 100 2 514,mark 225 2 532,
   mark 80 3 118,mark 90 3 424,mark 70 4 36,mark 75 4 196,
   mark 80 4 93,mark 65 5 70,mark 70 5 147,mark 60 6 37,
   mark 65 6 101,mark 60 7 83,mark 60 8 37,mark 55 10 17,
   mark 60 10 2,pin 35 10 37,pin 40 10 102,pin 45 10 116,
   pin 50 8 129,pin 55 8 127]
theorem band40 : FiniteCuts19227.Band 40 41 8000 8499 :=
  bands (h:=6500) rows40 [25,30,32,33,35,40,45,50,55,60,65,70,75,80,90,100]
    [8075,8170,8285,8424,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.DoubleWindow
