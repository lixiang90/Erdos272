module

public import Erdos272.Certificates.N9000.EndpointBands

@[expose] public section
namespace JSP233.FibreWindow
open EndpointWindow EndpointWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows32 : List Row :=
  [mark 225 1 3450,mark 100 2 418,mark 225 2 732,mark 80 3 18,
   mark 90 3 461,mark 100 3 96,mark 75 4 101,mark 80 4 193,
   mark 75 5 92,pin 30 8 47,pin 35 8 89,pin 40 8 102,
   pin 45 6 107,pin 45 8 9,pin 50 5 129,pin 55 5 143,
   pin 60 5 156,pin 65 5 170,pin 70 4 183,pin 75 4 4]
theorem band32 : FiniteCuts19227.Band 32 32 8500 8999 :=
  bands (h:=6900) rows32 [24,25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8520,8547,8578,8613,8658,8709,8768,8836,8910,8991,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows33 : List Row :=
  [mark 225 1 3450,mark 100 2 418,mark 225 2 732,mark 80 3 18,
   mark 90 3 461,mark 100 3 96,mark 75 4 106,mark 80 4 193,
   mark 70 5 27,mark 75 5 91,pin 30 8 32,pin 35 8 89,
   pin 40 8 102,pin 45 6 64,pin 45 7 52,pin 50 6 129,
   pin 55 5 143,pin 60 5 156,pin 65 5 170,pin 70 4 157]
theorem band33 : FiniteCuts19227.Band 33 33 8500 8999 :=
  bands (h:=6900) rows33 [25,26,27,28,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8522,8548,8580,8617,8662,8712,8772,8840,8912,8998,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows34 : List Row :=
  [mark 225 1 3450,mark 100 2 418,mark 225 2 732,mark 80 3 18,
   mark 90 3 461,mark 100 3 96,mark 75 4 152,mark 80 4 193,
   mark 70 5 112,mark 75 5 44,mark 70 6 42,pin 30 9 32,
   pin 35 9 89,pin 40 9 102,pin 45 6 116,pin 50 6 129,
   pin 55 6 143,pin 60 5 156,pin 65 5 170,pin 70 5 30]
theorem band34 : FiniteCuts19227.Band 34 34 8500 8999 :=
  bands (h:=6900) rows34 [25,26,27,28,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8528,8566,8609,8660,8720,8788,8868,8959,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows35 : List Row :=
  [mark 225 1 3450,mark 100 2 418,mark 225 2 732,mark 80 3 18,
   mark 90 3 461,mark 100 3 96,mark 75 4 152,mark 80 4 193,
   mark 70 5 148,mark 75 5 44,mark 65 6 38,mark 70 6 36,
   pin 30 10 16,pin 35 10 89,pin 40 8 80,pin 40 9 22,
   pin 45 7 116,pin 50 6 129,pin 55 6 143,pin 60 6 156,
   pin 65 5 133]
theorem band35 : FiniteCuts19227.Band 35 35 8500 8999 :=
  bands (h:=6900) rows35 [25,27,28,29,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8544,8595,8655,8732,8820,8918,8999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FibreWindow
