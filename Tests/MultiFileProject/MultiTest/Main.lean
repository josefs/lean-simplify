import MultiTest.Base
import MultiTest.Unused

namespace MultiTest

def entryPoint (n : Nat) : Nat :=
  let cfg : Config := { limit := n, deadFlag := true }
  let a := helperUnusedHyp cfg.limit rfl
  let b := helperSingleUse a
  helperMultiUse b + helperMultiUse n

end MultiTest
