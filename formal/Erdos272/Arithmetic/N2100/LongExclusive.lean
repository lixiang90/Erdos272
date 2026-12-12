module

public import Erdos272.Certificates.N2100.ExclusiveBands

@[expose] public section
namespace JSP233.ExclusiveWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows32 : List Row :=
  [mark 55 1 1,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 223,mark 90 1 97,mark 45 2 23,
   mark 50 2 143,mark 55 2 165,mark 40 3 63,mark 45 3 109,
   mark 40 4 90,mark 40 5 32,mark 40 6 11,mark 40 7 12,
   pin 225 5 182]
theorem band32 : FiniteCuts19227.Band 32 33 2100 2299 :=
  bands (h:=2175) rows32 [19,21,22,23,24,25,26,27,28,29,40,45,50,55,60,65,70,75,80,90]
    1044 201 [2113,2131,2155,2184,2220,2263,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows34 : List Row :=
  [mark 60 1 81,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 154,mark 50 2 96,mark 55 2 165,
   mark 60 2 72,mark 40 3 4,mark 45 3 131,mark 50 3 48,
   mark 40 4 76,mark 40 5 42,mark 40 6 18,mark 40 7 17,
   mark 40 8 2,mark 40 9 3,pin 225 5 125]
theorem band34 : FiniteCuts19227.Band 34 36 2100 2299 :=
  bands (h:=2175) rows34 [19,20,21,22,23,24,25,26,27,28,29,31,32,40,45,50,55,60,65,70,75,80,90]
    1215 138 [2145,2205,2282,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List Row :=
  [mark 65 1 197,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 238,mark 50 2 15,mark 55 2 165,mark 60 2 152,
   mark 65 2 17,mark 45 3 34,mark 50 3 129,mark 45 4 93,
   mark 40 5 31,mark 45 5 5,mark 40 6 47,mark 40 7 3,
   mark 40 8 17,pin 225 5 41]
theorem band37 : FiniteCuts19227.Band 37 44 2100 2299 :=
  bands (h:=2175) rows37 [21,22,23,25,26,27,28,29,31,32,33,34,35,40,45,50,55,60,65,70,75,80,90]
    1581 45 [2248,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [mark 65 1 142,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 278,mark 55 2 138,mark 60 2 152,mark 65 2 72,
   mark 50 3 107,mark 55 3 27,mark 45 4 39,mark 50 4 37]
theorem band45 : FiniteCuts19227.Band 45 113 2100 2299 :=
  bands (h:=2175) rows45 [31,37,39,40,41,43,45,50,55,60,65,70,75,80,90]
    2175 0 [2218,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.ExclusiveWindow
