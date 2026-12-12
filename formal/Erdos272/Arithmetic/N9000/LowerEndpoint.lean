module

public import Erdos272.Certificates.N9000.EndpointBands

@[expose] public section
namespace JSP233.EndpointWindow
open EndpointWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows29 : List Row :=
  [mark 225 1 3650,mark 100 2 271,mark 225 2 932,mark 90 3 149,
   mark 100 3 244,mark 90 4 90,pin 30 8 61,pin 35 5 39,
   pin 35 6 50,pin 40 5 102,pin 45 4 106,pin 45 5 10,
   pin 50 4 129,pin 55 4 143,pin 60 4 156,pin 65 4 170,
   pin 70 3 183,pin 75 3 196,pin 80 3 211,pin 85 3 223]
theorem band29 : FiniteCuts19227.Band 29 30 9000 9999 :=
  bands (h:=7300) rows29 [21,23,24,25,26,30,35,40,45,50,55,60,65,70,75,80,85,90,100]
    [9051,9117,9196,9287,9388,9504,9630,9760,9898,9999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows31 : List Row :=
  [mark 225 1 3650,mark 100 2 285,mark 225 2 932,mark 90 3 365,
   mark 100 3 230,mark 80 4 146,mark 90 4 96,mark 80 5 66,
   pin 30 8 47,pin 35 8 89,pin 40 6 52,pin 40 8 50,
   pin 45 5 116,pin 50 5 129,pin 55 5 143,pin 60 5 156,
   pin 65 4 170,pin 70 4 183,pin 75 4 196]
theorem band31 : FiniteCuts19227.Band 31 32 9000 9999 :=
  bands (h:=7300) rows31 [23,24,25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [9040,9086,9140,9204,9280,9360,9454,9557,9664,9776,9889,9999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows33 : List Row :=
  [mark 225 1 3650,mark 100 2 285,mark 225 2 932,mark 90 3 379,
   mark 100 3 230,mark 75 4 51,mark 80 4 211,mark 90 4 82,
   mark 75 5 146,pin 30 8 32,pin 35 8 89,pin 40 8 102,
   pin 45 6 64,pin 45 7 52,pin 50 6 129,pin 55 6 143,
   pin 60 5 156,pin 65 5 170,pin 70 4 33,pin 70 5 150]
theorem band33 : FiniteCuts19227.Band 33 34 9000 9999 :=
  bands (h:=7300) rows33 [25,26,27,28,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [9032,9074,9121,9179,9248,9330,9420,9517,9628,9744,9860,9980,9999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.EndpointWindow
