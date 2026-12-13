module

public import Erdos272.Retention.N764.BalanceDensity

@[expose] public section
namespace JSP233.BalanceWeights
open BalanceDensity BalanceSquare
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem start : Stage 11 (0/1000) (85758209/153679680) (779/100) (28719/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨89/100,15541/1000,14496/1000,?_⟩,⟨93/100,16578/1000,15581/1000,?_⟩,⟨16838/1000,.inl ?_⟩,⟨18304/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,BalanceSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem seven : Stage 11 (46/1000) (85758209/153679680) (779/100) (27500/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨83/100,14452/1000,13852/1000,?_⟩,⟨91/100,15137/1000,14321/1000,?_⟩,⟨15794/1000,.inl ?_⟩,⟨17315/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,BalanceSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem six : Stage 6 (0/1000) (61/144+1/25+1/36) (779/100) (23805/100) := by
  refine .inr ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),.inr ⟨by decide,34/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third6_0),(by convert ReachExterior.third6_70 using 1; norm_num),
    ⟨86/100,12726/1000,11839/1000,?_⟩,⟨90/100,13351/1000,12502/1000,?_⟩,⟨13115/1000,.inl ?_⟩,⟨13858/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,BalanceSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem four : Stage 4 (0/1000) (61/144) (779/100) (20781/100) := by
  refine .inr ⟨by decide,_,.inl Dual1310Window.four,.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third4_0),(by convert ReachExterior.third4_70 using 1; norm_num),
    ⟨84/100,10414/1000,9423/1000,?_⟩,⟨88/100,10119/1000,9378/1000,?_⟩,⟨11728/1000,.inl ?_⟩,⟨12588/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,BalanceSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem three : Stage 3 (0/1000) (13/36) (779/100) (17256/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8449/1000,7664/1000,?_⟩,⟨86/100,8665/1000,7795/1000,?_⟩,⟨8614/1000,.inl ?_⟩,⟨9268/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,BalanceSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem bridge : Stage 3 (0/1000) (13/36) (581/100) (15016/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨80/100,8481/1000,7812/1000,?_⟩,⟨85/100,8645/1000,7936/1000,?_⟩,⟨8666/1000,.inl ?_⟩,⟨9320/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,BalanceSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem two : Stage 2 (0/1000) (1/4) (454/100) (11746/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨80/100,7309/1000,6566/1000,?_⟩,⟨7804/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,BalanceSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem twice : Stage 2 (0/1000) (1/4) (316/100) (9990/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7232/1000,6662/1000,?_⟩,⟨7849/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,BalanceSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem third : Stage 2 (0/1000) (1/4) (257/100) (9354/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7239/1000,6672/1000,?_⟩,⟨7872/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,BalanceSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem last : Stage 2 (0/1000) (1/4) (241/100) (9173/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7241/1000,6675/1000,?_⟩,⟨7879/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,BalanceSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem unit : Stage 1 (0/1000) (0) (236/100) (7000/100) := by
  refine .inl ⟨76/100,5025/1000,4575/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,BalanceSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem finish : Stage 1 (0/1000) (0) (188/100) (6517/100) := by
  refine .inl ⟨75/100,4939/1000,4598/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,BalanceSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

end JSP233.BalanceWeights
