module

public import Erdos272.Counting.N19227.FiniteCuts19227

@[expose] public section
namespace JSP233.IntersectionWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem bandA : FiniteCuts19227.Band 66 76 18730 19042 :=
  FiniteCuts19227.large (q:=.marked ⟨66,199,29,12000⟩) (pc:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem bandB : FiniteCuts19227.Band 77 237 18730 19042 :=
  FiniteCuts19227.large (q:=.marked ⟨77,223,30,15000⟩) (pc:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem bandC : FiniteCuts19227.Band 238 1586 18730 19042 :=
  FiniteCuts19227.large (q:=.uniform 238) (pc:=80)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end JSP233.IntersectionWindow
