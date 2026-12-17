import Litt.CoinKernel
import Litt.CoinConst
import Litt.CoinShort
import Litt.CoinLong

/-!
# Finite-horizon comparison for the fair coin
-/

namespace Litt

theorem litt_coin : TargetCoin :=
  coinAssembly partA partB partC coinKernel coinConst coinJ coinSelf coinLong coinShort

#print axioms litt_coin

end Litt
