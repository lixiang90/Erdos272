module

public import Erdos272.Certificates.N12000.PowerBands

@[expose] public section
namespace JSP233.PowerWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows33 : List AnchorWindow.Row :=
  [mark 1 4800,mark 2 1600,mark 3 650,mark 4 390,
   mark 5 115,pin 30 8 69,pin 35 8 83,pin 40 8 97,
   pin 45 8 110,pin 50 5 53,pin 50 8 70,pin 55 5 137,
   pin 60 5 151,pin 65 5 164,pin 70 5 177,pin 75 5 191,
   pin 80 3 204,pin 85 3 218,pin 90 3 179]
theorem band33 : FiniteCuts19227.Band 33 36 12000 12999 :=
  bands (h:=9600) rows33 [25,30,35,40,45,50,55,60,65,70,75,80,85,90]
    [12152,12336,12544,12775,12999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List AnchorWindow.Row :=
  [mark 1 4800,mark 2 1601,mark 3 800,mark 4 481,
   mark 5 175,mark 6 56,mark 7 41,pin 35 12 83,
   pin 40 12 97,pin 45 8 110,pin 50 8 123,pin 55 8 137,
   pin 60 5 136,pin 60 8 15,pin 65 5 164,pin 70 5 177,
   pin 75 5 191,pin 80 5 204]
theorem band37 : FiniteCuts19227.Band 37 40 12000 12999 :=
  bands (h:=9600) rows37 [25,30,35,40,45,50,55,60,65,70,75,80]
    [12096,12215,12355,12520,12707,12912,12999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows41 : List AnchorWindow.Row :=
  [mark 1 4800,mark 2 1600,mark 3 800,mark 4 480,
   mark 5 291,mark 6 208,mark 7 156,mark 8 13,
   pin 35 15 83,pin 40 15 97,pin 45 10 47,pin 45 15 63,
   pin 50 8 123,pin 55 8 137,pin 60 8 151,pin 65 8 164,
   pin 70 5 177]
theorem band41 : FiniteCuts19227.Band 41 44 12000 12999 :=
  bands (h:=9600) rows41 [25,30,35,40,45,50,55,60,65,70]
    [12052,12120,12203,12300,12412,12546,12699,12865,12999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows45 : List AnchorWindow.Row :=
  [mark 1 4801,mark 2 1600,mark 3 800,mark 4 481,
   mark 5 321,mark 6 229,mark 7 172,mark 8 96,
   pin 25 22 65,pin 35 18 7,pin 40 18 97,pin 45 10 110,
   pin 50 10 123,pin 55 10 137,pin 60 8 151,pin 65 8 164,
   pin 70 8 28]
theorem band45 : FiniteCuts19227.Band 45 47 12000 12999 :=
  bands (h:=9600) rows45 [25,30,35,40,45,50,55,60,65,70]
    [12096,12220,12377,12560,12771,12999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows48 : List AnchorWindow.Row :=
  [mark 1 4800,mark 2 1601,mark 3 800,mark 4 480,
   mark 5 321,mark 6 229,mark 7 140,mark 8 102,
   mark 9 82,pin 25 22 99,pin 40 22 65,pin 45 10 110,
   pin 50 10 123,pin 55 10 137,pin 60 8 151,pin 65 8 137]
theorem band48 : FiniteCuts19227.Band 48 50 12000 12999 :=
  bands (h:=9600) rows48 [25,30,35,40,45,50,55,60,65]
    [12056,12131,12224,12336,12472,12641,12834,12999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.PowerWindow
