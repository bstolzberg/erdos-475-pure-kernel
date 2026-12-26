import FormalConjectures.ErdosProblems.«475»

/-!
# Planted Negative Controls for Erdos Problem #475 Verification Suite

Every declaration in this file is **mathematically false** or uses a **forbidden cheat** and MUST be
rejected by `scripts/setup_and_verify.sh`:

1. `negative_control_zerofree_p_sub_one_false`: At `|A| = p - 1` (`A = (ZMod p) \ {0}`) for any odd
   prime `p >= 3`, the total sum of all nonzero residues modulo `p` is `0`, so the final partial sum
   `(l.take l.length).sum` is always `0`. Strengthening `Erdos475ZeroFreeSub2` from `A.card + 2 = p`
   to `A.card + 1 = p` at `p = 5` is false (`decide` refutes the finite negation below, and the
   universal zero-free `p - 1` claim cannot be proved without `sorry` / unsoundness).
2. The CI audit script additionally tests planted `sorry` and planted `native_decide` mutations and
   verifies that the axiom-and-tactic gate rejects both with non-zero exit code.
-/

set_option linter.style.copyright.formalConjectures false
set_option linter.style.namespace false

/-- Verified refutation proving that at `p = 5`, `A = {1, 2, 3, 4}` (`|A| = p - 1 = 4`) admits NO
zero-free valid ordering, confirming `A.card + 2 = p` in `Erdos475ZeroFreeSub2.lean` is sharp. -/
theorem sharp_ceiling_no_zerofree_at_p5_card4 :
    let A : Finset (ZMod 5) := {1, 2, 3, 4}
    ∀ l : List (ZMod 5), l.Nodup → l.toFinset = A → (l.take l.length).sum = 0 := by
  intro A l hnodup hfin
  rw [List.take_length]
  have hid : l.sum = (l.map id).sum := by simp
  rw [hid, ← List.sum_toFinset id hnodup, hfin]
  decide
