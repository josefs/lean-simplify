import Init.Data.Nat.Basic
import Init.Data.List.Basic

namespace SingleFileTest

-- 1. Unused typeclass instance `[DecidableEq Nat]` (never used in type or body)
theorem unusedInstThm [DecidableEq Nat] (n : Nat) : n + 0 = n :=
  Nat.add_zero n

-- 2. Unused Prop hypothesis `(h : n = n)` with call site
private theorem withUnusedHyp (n : Nat) (h : n = n) : n + 0 = n :=
  Nat.add_zero n

theorem callUnusedHyp (k : Nat) : k + 0 = k :=
  withUnusedHyp k rfl

-- 3. Unused data argument `(unused : Nat)` with call site
private def withUnusedArg (x : Nat) (unused : Nat) : Nat :=
  x + 1

def callUnusedArg (a : Nat) : Nat :=
  withUnusedArg a 99

-- 4. Single-use private helper (SHOULD be inlined)
private def singleUseHelper (x : Nat) : Nat :=
  x + 2

def usesSingleOnce (a : Nat) : Nat :=
  singleUseHelper a

-- 5. Multi-use private helper (MUST NOT be inlined!)
private def multiUseHelper (x : Nat) : Nat :=
  x * 3

def usesMultiTwice (a : Nat) : Nat :=
  multiUseHelper a + multiUseHelper (a + 1)

-- 6. Recursive private helper used once (MUST NOT be inlined!)
private def recHelper : Nat → Nat
  | 0 => 0
  | n + 1 => recHelper n + 1

def usesRecOnce (a : Nat) : Nat :=
  recHelper a

-- 7. Local zeta-reduction (`--inline-local`) & dead locals (`--dead-locals`) & type ascriptions (`--drop-type-ascriptions`)
theorem localDemo (n : Nat) : n + 0 = n := by
  classical
  have deadH : True := trivial
  let deadX : Nat := 42
  have singleH : n + 0 = n := Nat.add_zero n
  simp [Nat.add_comm, singleH]

-- 8. Expression reductions (`--reduce-expr`): beta, iota, eta, `by exact`, `by rfl`, `id`
def betaDemo (a : Nat) : Nat :=
  (fun x => x + 1) a

def iotaPairDemo (a b : Nat) : Nat :=
  (a, b).1 + Prod.snd (a, b) + ((⟨a, b⟩ : Nat × Nat)).1

def iotaIfDemo (a b : Nat) : Nat :=
  if true then a else b

def idDemo (a : Nat) : Nat :=
  id a

def etaDemo : Nat → Nat :=
  fun x => Nat.succ x

theorem byExactDemo (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n

theorem byRflDemo (n : Nat) : n = n := by
  rfl

-- 9. Redundant type ascription `(n : Nat)` vs necessary one `(0 : Int)`
def ascriptionDemo (n : Nat) : Nat :=
  (n : Nat) + 1

def necessaryAscription : Nat :=
  (0 : Int).natAbs

-- 10. Dead private declaration (SHOULD be removed)
private def deadPrivateDef (x : Nat) : Nat :=
  x + 100

-- 11. Dead structure field (field `unusedTag` never projected)
private structure MyRecord where
  val : Nat
  unusedTag : Nat

def useRecord (k : Nat) : Nat :=
  let r : MyRecord := { val := k, unusedTag := 7 }
  r.val

-- 12. Ascription in a theorem statement (MUST NOT be dropped: `n + 1 > 0` would still
--     typecheck, but over `Nat` instead of `Int`, changing what the theorem states)
theorem castStatement (n : Nat) : (n : Int) + 1 > 0 := by omega

-- 13. Layout polish: removing the bullet's `let` keeps `· exact …` on one line, and
--     `exact id (Ne.symm hy)` becomes `Ne.symm hy` without leftover parentheses
theorem bulletDemo (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · let x := hp
    exact x
  · exact hq

theorem idParenDemo (a b : Nat) (hy : a ≠ b) : b ≠ a := by
  exact id (Ne.symm hy)

end SingleFileTest
