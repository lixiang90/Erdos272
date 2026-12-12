module

public import Erdos272.Certificates.N9000.EndpointBands

@[expose] public section
namespace JSP233.EndpointWindow
open EndpointWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows35 : List Row :=
  [mark 225 1 3650,mark 100 2 285,mark 225 2 932,mark 90 3 379,
   mark 100 3 230,mark 75 4 72,mark 80 4 211,mark 90 4 82,
   mark 70 5 73,mark 75 5 124,mark 70 6 94,pin 30 10 16,
   pin 35 10 89,pin 40 8 91,pin 40 10 11,pin 45 7 116,
   pin 50 7 129,pin 55 6 143,pin 60 6 156,pin 65 5 170,
   pin 70 5 17]
theorem band35 : FiniteCuts19227.Band 35 36 9000 9999 :=
  bands (h:=7300) rows35 [25,27,28,29,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [9063,9141,9233,9339,9463,9600,9744,9899,9999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List Row :=
  [mark 225 1 3600,mark 100 2 318,mark 225 2 882,mark 90 3 404,
   mark 100 3 196,mark 75 4 92,mark 80 4 211,mark 90 4 57,
   mark 70 5 119,mark 75 5 104,mark 65 6 54,mark 70 6 64,
   mark 65 7 8,mark 65 8 1,pin 35 8 72,pin 40 8 102,
   pin 45 8 116,pin 50 7 129,pin 55 7 143,pin 60 6 156,
   pin 65 6 109]
theorem band37 : FiniteCuts19227.Band 37 38 9000 9999 :=
  bands (h:=7200) rows37 [25,29,30,31,35,40,45,50,55,60,65,70,75,80,90,100]
    [9100,9216,9348,9496,9660,9828,9999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows39 : List Row :=
  [mark 225 1 3600,mark 100 2 318,mark 225 2 882,mark 90 3 404,
   mark 100 3 196,mark 75 4 92,mark 80 4 211,mark 90 4 57,
   mark 70 5 136,mark 75 5 104,mark 65 6 108,mark 70 6 47,
   mark 60 7 19,mark 65 7 63,mark 60 9 22,mark 60 10 18,
   pin 35 9 55,pin 40 9 102,pin 45 9 116,pin 50 8 14,
   pin 50 9 116,pin 55 7 143,pin 60 7 99]
theorem band39 : FiniteCuts19227.Band 39 41 9000 9999 :=
  bands (h:=7200) rows39 [25,30,31,32,35,40,45,50,55,60,65,70,75,80,90,100]
    [9060,9130,9213,9309,9417,9537,9660,9792,9928,9999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.EndpointWindow
