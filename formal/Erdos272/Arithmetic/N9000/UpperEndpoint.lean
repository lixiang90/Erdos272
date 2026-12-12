module

public import Erdos272.Certificates.N9000.EndpointBands

@[expose] public section
namespace JSP233.EndpointWindow
open EndpointWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows42 : List Row :=
  [mark 225 1 3550,mark 100 2 352,mark 225 2 832,mark 90 3 429,
   mark 100 3 163,mark 75 4 112,mark 80 4 211,mark 90 4 32,
   mark 70 5 153,mark 75 5 84,mark 65 6 139,mark 70 6 31,
   mark 60 7 26,mark 65 7 32,mark 60 8 83,mark 60 9 48,
   pin 35 12 19,pin 40 12 102,pin 45 10 63,pin 45 12 54,
   pin 50 9 129,pin 55 8 143]
theorem band42 : FiniteCuts19227.Band 42 45 9000 9999 :=
  bands (h:=7100) rows42 [25,30,34,35,40,45,50,55,60,65,70,75,80,90,100]
    [9060,9128,9207,9304,9408,9520,9640,9766,9888,9999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows46 : List Row :=
  [mark 225 1 3500,mark 100 2 385,mark 225 2 782,mark 90 3 454,
   mark 100 3 130,mark 75 4 132,mark 80 4 211,mark 90 4 7,
   mark 70 5 170,mark 75 5 64,mark 65 6 153,mark 70 6 14,
   mark 60 7 108,mark 65 7 17,mark 55 8 50,mark 60 8 48,
   mark 55 9 53,mark 55 11 32,pin 40 12 46,pin 40 15 56,
   pin 45 11 116,pin 50 11 129,pin 55 11 10]
theorem band46 : FiniteCuts19227.Band 46 51 9000 9999 :=
  bands (h:=7000) rows46 [30,35,40,45,50,55,60,65,70,75,80,90,100]
    [9104,9222,9360,9504,9659,9812,9964,9999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows52 : List Row :=
  [mark 225 1 3500,mark 100 2 359,mark 225 2 782,mark 90 3 402,
   mark 100 3 156,mark 75 4 54,mark 80 4 211,mark 90 4 59,
   mark 70 5 68,mark 75 5 142,mark 65 6 51,mark 70 6 116,
   mark 60 7 5,mark 65 7 119,mark 60 8 98,mark 55 9 24,
   mark 60 9 54,mark 55 10 64,mark 55 12 45,mark 50 13 27,
   mark 55 13 11,pin 40 17 49,pin 45 17 115]
theorem band52 : FiniteCuts19227.Band 52 67 9000 9999 :=
  bands (h:=7000) rows52 [30,35,40,45,46,47,48,49,50,55,60,65,70,75,80,90,100]
    [9140,9309,9504,9708,9917,9999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.EndpointWindow
