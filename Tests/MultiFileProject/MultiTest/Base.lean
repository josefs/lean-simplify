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

structure Swap where
  toFun : Nat × Nat → Nat × Nat
  inj' : Function.Injective toFun

-- Imported definition: dropping `id` changes the statement of the abstracted proof
-- `swap._proof_1` from `Function.Injective _` to its unfolding, which downstream proofs that
-- unfold `swap` can observe, so the edit must be rejected.
def swap : Swap where
  toFun p := (p.2, p.1)
  inj' := id fun a b h => by
    cases a; cases b; simp at h; simp [h]

def deadPublicHelper (x : Nat) : Nat :=
  x + 999

end MultiTest
