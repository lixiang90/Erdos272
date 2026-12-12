module

public import Erdos272.Certificates.N9000.EndpointBands

@[expose] public section
namespace JSP233.FibreWindow
open EndpointWindow EndpointWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows36 : List Row :=
  [mark 225 1 3400,mark 100 2 452,mark 225 2 682,mark 80 3 43,
   mark 90 3 461,mark 100 3 63,mark 75 4 172,mark 80 4 168,
   mark 70 5 172,mark 75 5 24,mark 65 6 82,mark 70 6 12,
   pin 35 9 28,pin 35 11 62,pin 40 7 63,pin 40 8 39,
   pin 45 7 116,pin 50 7 129,pin 55 6 143,pin 60 6 156,
   pin 65 5 89]
theorem band36 : FiniteCuts19227.Band 36 36 8500 8999 :=
  bands (h:=6800) rows36 [25,28,29,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8560,8634,8712,8805,8908,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List Row :=
  [mark 225 1 3400,mark 100 2 452,mark 225 2 682,mark 80 3 43,
   mark 90 3 461,mark 100 3 63,mark 75 4 172,mark 80 4 168,
   mark 65 5 3,mark 70 5 183,mark 75 5 24,mark 65 6 118,
   mark 65 7 8,mark 65 8 1,pin 35 8 72,pin 40 8 102,
   pin 45 8 116,pin 50 7 129,pin 55 7 143,pin 60 6 156,
   pin 65 6 42]
theorem band37 : FiniteCuts19227.Band 37 37 8500 8999 :=
  bands (h:=6800) rows37 [25,29,30,31,35,40,45,50,55,60,65,70,75,80,90,100]
    [8575,8664,8766,8887,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows38 : List Row :=
  [mark 225 1 3400,mark 100 2 452,mark 225 2 682,mark 80 3 43,
   mark 90 3 461,mark 100 3 63,mark 75 4 172,mark 80 4 168,
   mark 65 5 3,mark 70 5 183,mark 75 5 24,mark 65 6 129,
   mark 65 8 30,mark 65 9 10,pin 35 9 55,pin 40 8 102,
   pin 45 8 116,pin 50 7 89,pin 50 8 41,pin 55 7 143,
   pin 60 6 116,pin 60 7 41]
theorem band38 : FiniteCuts19227.Band 38 38 8500 8999 :=
  bands (h:=6800) rows38 [25,30,31,32,35,40,45,50,55,60,65,70,75,80,90,100]
    [8580,8677,8790,8919,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows39 : List Row :=
  [mark 225 1 3450,mark 100 2 418,mark 225 2 732,mark 80 3 18,
   mark 90 3 461,mark 100 3 96,mark 75 4 152,mark 80 4 193,
   mark 65 5 3,mark 70 5 183,mark 75 5 44,mark 65 6 148,
   mark 60 7 62,mark 65 7 20,mark 60 9 22,mark 60 10 18,
   pin 35 9 55,pin 40 9 102,pin 45 9 116,pin 50 8 14,
   pin 50 9 116,pin 55 7 143,pin 60 7 56]
theorem band39 : FiniteCuts19227.Band 39 40 8500 8999 :=
  bands (h:=6900) rows39 [25,30,31,32,35,40,45,50,55,60,65,70,75,80,90,100]
    [8530,8568,8614,8672,8740,8820,8910,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FibreWindow
