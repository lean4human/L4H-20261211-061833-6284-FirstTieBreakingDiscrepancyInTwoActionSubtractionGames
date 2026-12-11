import Mathlib

def wishpool_target_prop : Prop :=
  let outcome := fun (smaller larger : ℕ) (friendly : Bool) (heap : ℕ) =>
    Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun _ => (0, 0))
      (fun _ previous remaining =>
        [smaller, larger].foldl (fun (best : ℕ × ℕ) removed =>
          if 0 < removed ∧ removed ≤ remaining then
            let continuation := previous (remaining - removed)
            let candidate := (removed + continuation.2, continuation.1)
            if best.1 < candidate.1 ∨
                (best.1 = candidate.1 ∧
                  ((friendly = true ∧ best.2 < candidate.2) ∨
                    (friendly = false ∧ candidate.2 < best.2))) then
              candidate
            else
              best
          else
            best) (0, 0))
      heap heap
  ∀ smaller larger : ℕ,
    0 < smaller → smaller < larger → larger < 2 * smaller →
    (∀ k : ℕ, 0 < k → k * larger ≠ (k + 1) * smaller) →
    ∃ n h : ℕ,
      0 < n ∧
      n * larger < (n + 1) * smaller ∧
      (n + 2) * smaller < (n + 1) * larger ∧
      h = (n + 2) * smaller + n * larger ∧
      outcome smaller larger true h ≠ outcome smaller larger false h ∧
      (∀ m : ℕ, m < h → outcome smaller larger true m = outcome smaller larger false m)
