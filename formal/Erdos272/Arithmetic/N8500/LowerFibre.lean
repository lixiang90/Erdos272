module

public import Erdos272.Certificates.N9000.EndpointBands

@[expose] public section
namespace JSP233.FibreWindow
open EndpointWindow EndpointWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows28 : List Row :=
  [mark 225 1 3386,mark 100 2 169,mark 225 2 696,mark 100 3 250,
   pin 30 6 54,pin 30 8 7,pin 35 4 89,pin 40 4 102,
   pin 45 4 116,pin 50 4 129,pin 55 4 143,pin 60 3 156,
   pin 65 3 170,pin 70 3 183,pin 75 3 196,pin 80 2 211,
   pin 85 2 223,pin 90 2 238,pin 95 2 97]
theorem band28 : FiniteCuts19227.Band 28 28 8500 8999 :=
  bands (h:=6800) rows28 [20,23,24,25,26,30,35,40,45,50,55,60,65,70,75,80,85,90,95,100]
    [8580,8676,8785,8911,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows29 : List Row :=
  [mark 225 1 3450,mark 100 2 330,mark 225 2 732,mark 90 3 152,
   mark 100 3 185,mark 90 4 87,pin 30 8 61,pin 35 5 64,
   pin 35 7 25,pin 40 5 102,pin 45 4 116,pin 50 4 129,
   pin 55 4 143,pin 60 4 156,pin 65 3 167,pin 65 4 3,
   pin 70 3 183,pin 75 3 196,pin 80 3 211,pin 85 2 223]
theorem band29 : FiniteCuts19227.Band 29 29 8500 8999 :=
  bands (h:=6900) rows29 [21,23,24,25,26,30,35,40,45,50,55,60,65,70,75,80,85,90,100]
    [8554,8620,8696,8786,8892,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 225 1 3450,mark 100 2 404,mark 225 2 732,mark 90 3 362,
   mark 100 3 110,mark 80 4 48,mark 90 4 100,pin 30 8 47,
   pin 35 5 28,pin 35 7 62,pin 40 5 102,pin 45 5 116,
   pin 50 5 129,pin 55 4 143,pin 60 4 156,pin 65 4 170,
   pin 70 4 183,pin 75 3 196,pin 80 3 163]
theorem band30 : FiniteCuts19227.Band 30 30 8500 8999 :=
  bands (h:=6900) rows30 [22,24,25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8537,8580,8634,8694,8764,8848,8942,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows31 : List Row :=
  [mark 225 1 3450,mark 100 2 418,mark 225 2 732,mark 90 3 461,
   mark 100 3 96,mark 80 4 193,mark 75 5 7,mark 80 5 19,
   pin 30 8 47,pin 35 8 89,pin 40 5 102,pin 45 5 116,
   pin 50 5 129,pin 55 5 143,pin 60 4 156,pin 65 4 170,
   pin 70 4 183,pin 75 3 16,pin 75 4 174]
theorem band31 : FiniteCuts19227.Band 31 31 8500 8999 :=
  bands (h:=6900) rows31 [23,25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8528,8562,8604,8652,8708,8778,8856,8942,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FibreWindow
