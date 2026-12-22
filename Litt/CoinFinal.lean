module

public import Litt.CoinKernel
public import Litt.CoinConst
public import Litt.CoinShort
public import Litt.CoinLong

@[expose] public section

/-!
# Finite-horizon comparison for the fair coin
-/

namespace Litt

theorem litt_coin : TargetCoin :=
  coinAssembly partA partB partC coinKernel coinConst coinJ coinSelf coinLong coinShort


end Litt
