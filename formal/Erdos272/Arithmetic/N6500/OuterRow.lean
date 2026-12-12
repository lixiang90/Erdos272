module

public import Erdos272.Certificates.N6500.RowBands

@[expose] public section
namespace JSP233.RowWindow
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows40 : List Row :=
  [mark 100 1 325,mark 225 1 2300,mark 80 2 147,mark 90 2 500,
   mark 100 2 228,mark 70 3 126,mark 75 3 236,mark 80 3 76,
   mark 60 4 9,mark 65 4 213,mark 70 4 41,mark 55 5 32,
   mark 60 5 143,mark 55 6 106,mark 50 7 51,mark 55 7 27,
   mark 50 8 41,mark 50 9 29,mark 50 11 2,pin 35 11 43,
   pin 40 9 97,pin 45 9 131,pin 50 8 22]
theorem band40 : FiniteCuts19227.Band 40 42 6500 6999 :=
  bands (h:=5250) rows40 [23,24,25,26,27,28,29,31,32,33,35,40,45,50,55,60,65,70,75,80,90,100]
    [6632,6798,6992,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows43 : List Row :=
  [mark 100 1 325,mark 225 1 2300,mark 80 2 147,mark 90 2 500,
   mark 100 2 228,mark 70 3 126,mark 75 3 236,mark 80 3 76,
   mark 60 4 9,mark 65 4 213,mark 70 4 41,mark 55 5 2,
   mark 60 5 143,mark 55 6 119,mark 50 7 22,mark 55 7 45,
   mark 50 8 58,mark 50 9 40,mark 50 10 20,mark 50 12 5,
   pin 40 12 61,pin 45 10 131]
theorem band43 : FiniteCuts19227.Band 43 49 6500 6999 :=
  bands (h:=5250) rows43 [25,26,27,28,29,31,32,33,34,35,36,37,40,45,50,55,60,65,70,75,80,90,100]
    [6668,6876,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows50 : List Row :=
  [mark 100 1 317,mark 225 1 2300,mark 80 2 86,mark 90 2 500,
   mark 100 2 236,mark 70 3 44,mark 75 3 236,mark 80 3 137,
   mark 65 4 119,mark 70 4 123,mark 60 5 63,mark 65 5 94,
   mark 60 6 82,mark 55 7 86,mark 60 7 7,mark 55 8 25,
   mark 50 9 4,mark 55 9 55,mark 50 10 24,mark 50 11 21,
   mark 50 13 14,pin 40 19 14]
theorem band50 : FiniteCuts19227.Band 50 67 6500 6999 :=
  bands (h:=5250) rows50 [29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,50,55,60,65,70,75,80,90,100]
    [6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.RowWindow
