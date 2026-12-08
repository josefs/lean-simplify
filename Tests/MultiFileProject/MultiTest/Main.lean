import MultiTest.Base
import MultiTest.Unused

namespace MultiTest

def entryPoint (n : Nat) : Nat :=
  let cfg : Config := { limit := n, deadFlag := true }
  let a := helperUnusedHyp cfg.limit rfl
  let b := helperSingleUse a
  helperMultiUse b + helperMultiUse n

theorem swap_apply : swap.toFun (1, 2) = (2, 1) := rfl

end MultiTest
