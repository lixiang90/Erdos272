module

public import Erdos272.Certificates.N2000.SplitBands

@[expose] public section
namespace JSP233.SplitWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows26 : List Row :=
  [mark 55 1 162,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 80,mark 40 2 35,mark 45 2 131,
   mark 50 2 143,mark 55 2 4,mark 40 3 160,mark 40 4 91,
   mark 40 5 13,pin 225 5 271]
theorem band26 : FiniteCuts19227.Band 26 26 2000 2099 :=
  bands (h:=2025) rows26 [15,16,17,18,19,20,21,22,23,24,40,45,50,55,60,65,70,75,80]
    749 300 [2011,2024,2040,2060,2082,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows27 : List Row :=
  [mark 55 1 135,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 92,mark 40 2 29,mark 45 2 131,
   mark 50 2 143,mark 55 2 31,mark 40 3 144,mark 40 4 93,
   mark 40 5 14,pin 225 5 260]
theorem band27 : FiniteCuts19227.Band 27 27 2000 2099 :=
  bands (h:=2025) rows27 [16,17,19,20,21,22,23,24,25,40,45,50,55,60,65,70,75,80]
    770 289 [2009,2021,2035,2052,2072,2096,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows28 : List Row :=
  [mark 55 1 120,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 116,mark 45 2 129,mark 50 2 143,
   mark 55 2 46,mark 40 3 163,mark 45 3 3,mark 40 4 77,
   mark 40 5 20,mark 40 6 10,pin 225 5 236]
theorem band28 : FiniteCuts19227.Band 28 28 2000 2099 :=
  bands (h:=2025) rows28 [17,18,19,20,21,22,23,25,26,40,45,50,55,60,65,70,75,80]
    822 262 [2004,2012,2021,2035,2052,2072,2097,2099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SplitWindow
