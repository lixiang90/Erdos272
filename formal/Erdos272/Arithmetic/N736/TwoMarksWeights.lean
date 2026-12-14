module

public import Erdos272.Retention.N736.TwoMarksDensity

@[expose] public section
namespace JSP233.TwoMarksWeights
open TwoMarksDensity TwoMarksSquare
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem start : Stage 11 (65/1000) (85758209/153679680) (791/100) (27527/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨84/100,13882/1000,13021/1000,?_⟩,⟨91/100,14768/1000,13666/1000,?_⟩,⟨15153/1000,.inl ?_⟩,⟨16781/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TwoMarksSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem seven : Stage 11 (66/1000) (85758209/153679680) (791/100) (26568/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨82/100,13872/1000,13277/1000,?_⟩,⟨90/100,14512/1000,13750/1000,?_⟩,⟨15118/1000,.inl ?_⟩,⟨16760/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TwoMarksSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem six : Stage 6 (67/1000) (61/144+1/25+1/36) (791/100) (22667/100) := by
  refine .inr ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),.inr ⟨by decide,34/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third6_0),(by convert ReachExterior.third6_70 using 1; norm_num),
    ⟨82/100,11183/1000,10366/1000,?_⟩,⟨88/100,11768/1000,10813/1000,?_⟩,⟨11771/1000,.inl ?_⟩,⟨12590/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TwoMarksSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem four : Stage 4 (0/1000) (61/144) (791/100) (20293/100) := by
  refine .inr ⟨by decide,_,.inl Dual1310Window.four,.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third4_0),(by convert ReachExterior.third4_70 using 1; norm_num),
    ⟨83/100,10348/1000,9508/1000,?_⟩,⟨88/100,10280/1000,9351/1000,?_⟩,⟨11630/1000,.inl ?_⟩,⟨12491/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TwoMarksSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem three : Stage 3 (0/1000) (13/36) (791/100) (17060/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8492/1000,7648/1000,?_⟩,⟨86/100,8826/1000,7785/1000,?_⟩,⟨8623/1000,.inl ?_⟩,⟨9198/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TwoMarksSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem bridge : Stage 3 (0/1000) (13/36) (612/100) (14841/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8492/1000,7670/1000,?_⟩,⟨85/100,8699/1000,7908/1000,?_⟩,⟨8670/1000,.inl ?_⟩,⟨9240/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TwoMarksSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem two : Stage 2 (0/1000) (1/4) (462/100) (11506/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7247/1000,6616/1000,?_⟩,⟨7641/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TwoMarksSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem twice : Stage 2 (0/1000) (1/4) (316/100) (9898/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7259/1000,6635/1000,?_⟩,⟨7693/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TwoMarksSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem third : Stage 2 (0/1000) (1/4) (266/100) (9282/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨78/100,7168/1000,6706/1000,?_⟩,⟨7714/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TwoMarksSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem extra : Stage 2 (0/1000) (1/4) (247/100) (9024/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨78/100,7170/1000,6709/1000,?_⟩,⟨7723/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TwoMarksSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem last : Stage 2 (0/1000) (1/4) (239/100) (8922/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨78/100,7171/1000,6711/1000,?_⟩,⟨7727/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TwoMarksSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem unit : Stage 1 (0/1000) (0) (236/100) (6809/100) := by
  refine .inl ⟨75/100,4954/1000,4572/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TwoMarksSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem finish : Stage 1 (0/1000) (0) (188/100) (6344/100) := by
  refine .inl ⟨75/100,4955/1000,4576/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TwoMarksSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

end JSP233.TwoMarksWeights
