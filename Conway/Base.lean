import Conway.Machine

/-!
# The base automaton (day 1)

`A1` reads a word `c₁ a₁ c₂ a₂ …` over the digits 1..5 from the right and remembers the parity
of what it has read and its first two digits. It rejects only

* `aᵢ = aᵢ₊₁ ≤ 3`, and
* `aᵢ = cᵢ₊₁ = aᵢ₊₁`.

Its state after reading a word `S ≠ []` is `1 + (|S| mod 2) + 2 * (S₀ + 8 * S₁)` (with `S₁ = 0`
if `|S| = 1`).
-/

namespace Conway

def baseDelta (st d : ℕ) : Option ℕ :=
  if d = 0 ∨ 5 < d then none
  else if st = 0 then some (2 + 2 * d)
  else if (st - 1) % 2 = 1 then some (1 + 2 * (d + 8 * (((st - 1) / 2) % 8)))
  else if d = ((st - 1) / 2) / 8 ∧ (d ≤ 3 ∨ ((st - 1) / 2) % 8 = d) then none
  else some (2 + 2 * (d + 8 * (((st - 1) / 2) % 8)))

def baseAcc (st : ℕ) : Bool := decide (st ≠ 0) && decide ((st - 1) % 2 = 0)

/-- Automaton of day 1. -/
def A1 : Dfa := ⟨baseDelta, baseAcc⟩

theorem A1_syms : ∀ q d, d ∉ syms → A1.delta q d = none := by
  intro q d hd
  have : d = 0 ∨ 5 < d := by
    simp only [syms, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    omega
  simp [A1, baseDelta, this]

end Conway
