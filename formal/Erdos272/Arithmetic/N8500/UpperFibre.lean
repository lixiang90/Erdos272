module

public import Erdos272.Certificates.N9000.EndpointBands

@[expose] public section
namespace JSP233.FibreWindow
open EndpointWindow EndpointWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows41 : List Row :=
  [mark 225 1 3350,mark 100 2 485,mark 225 2 632,mark 80 3 68,
   mark 90 3 461,mark 100 3 30,mark 75 4 192,mark 80 4 143,
   mark 65 5 37,mark 70 5 183,mark 75 5 4,mark 60 6 10,
   mark 65 6 134,mark 60 7 68,mark 60 8 63,mark 60 11 16,
   pin 35 11 21,pin 40 11 102,pin 45 9 91,pin 45 11 26,
   pin 50 8 129,pin 55 8 143]
theorem band41 : FiniteCuts19227.Band 41 42 8500 8999 :=
  bands (h:=6700) rows41 [25,30,33,34,35,40,45,50,55,60,65,70,75,80,90,100]
    [8580,8676,8784,8904,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows43 : List Row :=
  [mark 225 1 3350,mark 100 2 485,mark 225 2 632,mark 80 3 68,
   mark 90 3 461,mark 100 3 30,mark 75 4 192,mark 80 4 143,
   mark 65 5 37,mark 70 5 183,mark 75 5 4,mark 60 6 7,
   mark 65 6 134,mark 60 7 31,mark 60 8 94,mark 55 9 25,
   mark 60 9 26,pin 40 12 18,pin 40 13 65,pin 45 10 116,
   pin 50 9 129,pin 55 9 119]
theorem band43 : FiniteCuts19227.Band 43 45 8500 8999 :=
  bands (h:=6700) rows43 [25,30,35,36,40,45,50,55,60,65,70,75,80,90,100]
    [8556,8622,8698,8788,8892,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows46 : List Row :=
  [mark 225 1 3350,mark 100 2 485,mark 225 2 632,mark 80 3 68,
   mark 90 3 461,mark 100 3 30,mark 75 4 192,mark 80 4 143,
   mark 65 5 37,mark 70 5 183,mark 75 5 4,mark 60 6 26,
   mark 65 6 134,mark 60 7 104,mark 55 8 67,mark 60 8 27,
   mark 55 9 47,mark 55 11 31,pin 40 13 59,pin 40 16 28,
   pin 45 11 116,pin 50 11 129]
theorem band46 : FiniteCuts19227.Band 46 50 8500 8999 :=
  bands (h:=6700) rows46 [30,35,38,40,45,50,55,60,65,70,75,80,90,100]
    [8576,8668,8775,8896,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows51 : List Row :=
  [mark 225 1 3350,mark 100 2 485,mark 225 2 632,mark 80 3 42,
   mark 90 3 461,mark 100 3 30,mark 75 4 142,mark 80 4 169,
   mark 70 5 170,mark 75 5 54,mark 65 6 146,mark 70 6 14,
   mark 60 7 50,mark 65 7 25,mark 60 8 94,mark 55 9 62,
   mark 60 9 14,mark 55 11 51,mark 55 12 31,pin 40 16 42,
   pin 45 16 71,pin 50 12 79]
theorem band51 : FiniteCuts19227.Band 51 55 8500 8999 :=
  bands (h:=6700) rows51 [30,35,40,43,45,46,47,50,55,60,65,70,75,80,90,100]
    [8967,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows56 : List Row :=
  [mark 225 1 3321,mark 100 2 427,mark 225 2 661,mark 90 3 443,
   mark 100 3 88,mark 75 4 79,mark 80 4 211,mark 90 4 18,
   mark 70 5 80,mark 75 5 117,mark 65 6 30,mark 70 6 104,
   mark 65 7 44,mark 65 8 94,mark 60 9 71,mark 65 9 4,
   mark 60 10 22,mark 60 11 51,mark 55 12 30,mark 60 12 13,
   pin 40 16 6,pin 45 16 77]
theorem band56 : FiniteCuts19227.Band 56 67 8500 8999 :=
  bands (h:=6700) rows56 [35,40,45,48,49,50,51,52,53,54,55,60,65,70,75,80,90,100]
    [8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FibreWindow
