namespace MultiTest

structure Config where
  limit : Nat
  deadFlag : Bool

def helperUnusedHyp [DecidableEq Nat] (n : Nat) (h : n = n) : Nat :=
  n + 1

def helperSingleUse (x : Nat) : Nat :=
  x * 2

def helperMultiUse (x : Nat) : Nat :=
  x + 10

def deadPublicHelper (x : Nat) : Nat :=
  x + 999

end MultiTest
