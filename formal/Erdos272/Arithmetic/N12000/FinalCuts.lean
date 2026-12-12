module

public import Erdos272.Certificates.N12000.PowerBands

@[expose] public section
namespace JSP233.PowerWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows51 : List AnchorWindow.Row :=
  [mark 1 4800,mark 2 1600,mark 3 800,mark 4 481,
   mark 5 320,mark 6 229,mark 7 172,mark 8 126,
   mark 9 61,mark 11 35,pin 25 25 118,pin 30 25 19,
   pin 45 12 110,pin 50 12 123,pin 55 10 137,pin 60 10 151,
   pin 65 8 67]
theorem band51 : FiniteCuts19227.Band 51 53 12000 12999 :=
  bands (h:=9600) rows51 [25,30,35,40,45,50,55,60,65]
    [12039,12092,12156,12240,12343,12470,12624,12804,12999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows54 : List AnchorWindow.Row :=
  [mark 1 4801,mark 2 1600,mark 3 800,mark 4 480,
   mark 5 321,mark 6 229,mark 7 172,mark 8 84,
   mark 9 107,mark 10 74,mark 11 24,pin 25 30 115,
   pin 30 30 25,pin 45 15 47,pin 45 18 14,pin 50 12 123,
   pin 55 12 137,pin 60 10 151]
theorem band54 : FiniteCuts19227.Band 54 56 12000 12999 :=
  bands (h:=9600) rows54 [25,30,35,40,45,50,55,60]
    [12048,12108,12187,12288,12413,12566,12750,12971,12999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows57 : List AnchorWindow.Row :=
  [mark 1 4801,mark 2 1600,mark 3 800,mark 4 480,
   mark 5 321,mark 6 225,mark 7 172,mark 8 134,
   mark 9 107,mark 10 25,mark 12 26,pin 25 30 125,
   pin 30 30 27,pin 35 30 16,pin 50 12 120,pin 55 12 137,
   pin 60 10 151]
theorem band57 : FiniteCuts19227.Band 57 59 12000 12999 :=
  bands (h:=9600) rows57 [25,30,35,40,45,50,55,60]
    [12096,12216,12375,12576,12822,12999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows60 : List AnchorWindow.Row :=
  [mark 1 4801,mark 2 1600,mark 3 800,mark 4 481,
   mark 5 321,mark 6 229,mark 7 172,mark 8 117,
   mark 10 88,mark 11 73,mark 12 23,pin 25 35 115,
   pin 30 35 30,pin 35 35 24,pin 55 15 137,pin 60 12 139]
theorem band60 : FiniteCuts19227.Band 60 63 12000 12999 :=
  bands (h:=9600) rows60 [25,30,35,40,45,50,55,60]
    [12117,12282,12496,12767,12999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows64 : List AnchorWindow.Row :=
  [mark 1 4800,mark 2 1601,mark 3 651,mark 4 481,
   mark 5 320,mark 6 229,mark 7 172,mark 8 134,
   mark 9 107,mark 10 88,mark 11 65,mark 14 46,
   pin 25 35 138,pin 30 35 34,pin 35 35 30,pin 40 30 16,
   pin 55 15 110,pin 55 18 28,pin 60 15 1]
theorem band64 : FiniteCuts19227.Band 64 67 12000 12999 :=
  bands (h:=9600) rows64 [25,30,35,40,45,50,55,60]
    [12282,12660,12999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.PowerWindow
