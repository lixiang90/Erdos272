module

public import Erdos272.Counting.N5600.GridTree

@[expose] public section
namespace JSP233.GridWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

theorem cost60 : certify 60 712=true := by decide +kernel
theorem cost65 : certify 65 778=true := by decide +kernel

end JSP233.GridWindow
