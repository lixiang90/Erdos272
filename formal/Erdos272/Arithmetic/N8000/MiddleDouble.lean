module

public import Erdos272.Certificates.N8000.DoubleBands

@[expose] public section
namespace JSP233.DoubleWindow
open DoubleWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows32 : List Row :=
  [mark 225 1 3250,mark 90 2 38,mark 100 2 514,mark 225 2 532,
   mark 80 3 118,mark 90 3 424,mark 70 4 5,mark 75 4 196,
   mark 80 4 93,mark 70 5 92,pin 30 8 47,pin 35 8 89,
   pin 40 8 102,pin 45 6 107,pin 45 8 9,pin 50 5 129,
   pin 55 5 143,pin 60 5 156,pin 65 5 170,pin 70 4 87]
theorem band32 : FiniteCuts19227.Band 32 32 8000 8499 :=
  bands (h:=6500) rows32 [24,25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8055,8121,8200,8293,8402,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows33 : List Row :=
  [mark 225 1 3250,mark 90 2 38,mark 100 2 514,mark 225 2 532,
   mark 80 3 118,mark 90 3 424,mark 70 4 35,mark 75 4 196,
   mark 80 4 93,mark 70 5 149,pin 30 8 46,pin 35 8 89,
   pin 40 8 102,pin 45 6 104,pin 45 8 13,pin 50 6 129,
   pin 55 6 143,pin 60 5 156,pin 65 5 170]
theorem band33 : FiniteCuts19227.Band 33 33 8000 8499 :=
  bands (h:=6500) rows33 [25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8052,8113,8189,8280,8387,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows34 : List Row :=
  [mark 225 1 3250,mark 90 2 38,mark 100 2 514,mark 225 2 532,
   mark 80 3 118,mark 90 3 424,mark 70 4 36,mark 75 4 196,
   mark 80 4 93,mark 65 5 9,mark 70 5 147,mark 65 6 42,
   pin 30 9 32,pin 35 9 89,pin 40 9 102,pin 45 6 116,
   pin 50 6 129,pin 55 6 143,pin 60 5 156,pin 65 5 120]
theorem band34 : FiniteCuts19227.Band 34 34 8000 8499 :=
  bands (h:=6500) rows34 [25,26,27,28,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8058,8130,8220,8324,8446,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows35 : List Row :=
  [mark 225 1 3250,mark 90 2 38,mark 100 2 514,mark 225 2 532,
   mark 80 3 118,mark 90 3 424,mark 70 4 36,mark 75 4 196,
   mark 80 4 93,mark 65 5 50,mark 70 5 147,mark 65 6 94,
   pin 30 10 16,pin 35 10 89,pin 40 7 40,pin 40 9 62,
   pin 45 7 116,pin 50 7 129,pin 55 6 143,pin 60 6 156,
   pin 65 5 27]
theorem band35 : FiniteCuts19227.Band 35 35 8000 8499 :=
  bands (h:=6500) rows35 [25,27,28,29,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8073,8162,8272,8404,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.DoubleWindow
