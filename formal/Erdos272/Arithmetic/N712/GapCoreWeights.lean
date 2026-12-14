module

public import Erdos272.Retention.N712.GapCoreDensity

@[expose] public section
namespace JSP233.GapCoreWeights
open GapCoreDensity GapCoreSquare
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem start : Stage 6 (61/144+1/25+1/36) (1065/100) (27792/100) := by
  refine .inr ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),.inr ⟨by decide,34/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third6_0),(by convert ReachExterior.third6_70 using 1; norm_num),
    ⟨86/100,12655/1000,11677/1000,?_⟩,⟨91/100,13405/1000,12225/1000,?_⟩,⟨12806/1000,.inl ?_⟩,⟨13592/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem six : Stage 6 (61/144+1/25+1/36) (860/100) (24548/100) := by
  refine .inr ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),.inr ⟨by decide,34/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third6_0),(by convert ReachExterior.third6_70 using 1; norm_num),
    ⟨86/100,12678/1000,11709/1000,?_⟩,⟨90/100,13295/1000,12357/1000,?_⟩,⟨12806/1000,.inl ?_⟩,⟨13655/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem four : Stage 4 (61/144) (872/100) (21380/100) := by
  refine .inr ⟨by decide,_,.inl Dual1310Window.four,.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third4_0),(by convert ReachExterior.third4_70 using 1; norm_num),
    ⟨84/100,10397/1000,9340/1000,?_⟩,⟨88/100,10169/1000,9291/1000,?_⟩,⟨11546/1000,.inl ?_⟩,⟨12403/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem three : Stage 3 (13/36) (851/100) (17607/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8419/1000,7600/1000,?_⟩,⟨86/100,8721/1000,7736/1000,?_⟩,⟨8603/1000,.inl ?_⟩,⟨9136/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem bridge : Stage 2 (1/4) (783/100) (15072/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨80/100,7288/1000,6482/1000,?_⟩,⟨7555/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem two : Stage 2 (1/4) (506/100) (12068/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨80/100,7300/1000,6504/1000,?_⟩,⟨7619/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem twice : Stage 2 (1/4) (354/100) (10274/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7208/1000,6587/1000,?_⟩,⟨7669/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem unit : Stage 1 (0) (406/100) (8406/100) := by
  refine .inl ⟨77/100,5105/1000,4502/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem third : Stage 1 (0) (230/100) (6753/100) := by
  refine .inl ⟨75/100,4911/1000,4538/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem extra : Stage 1 (0) (189/100) (6278/100) := by
  refine .inl ⟨75/100,4911/1000,4541/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem last : Stage 1 (0) (177/100) (6145/100) := by
  refine .inl ⟨75/100,4911/1000,4542/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem finish : Stage 1 (0) (174/100) (6101/100) := by
  refine .inl ⟨75/100,4911/1000,4542/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

end JSP233.GapCoreWeights
