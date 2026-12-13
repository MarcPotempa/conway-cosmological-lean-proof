import Conway.Main

/-!
# The bound 24 is sharp

The 23rd derivation of `333222112` is not a splitting concatenation of elements.
-/

namespace Conway

/-- A refutation of `NeverStarts d v` within three steps. -/
def bad (d : ℕ) (v : List ℕ) : Bool :=
  decide (v.head? = some d) || decide ((las v).head? = some d) ||
    decide ((las (las v)).head? = some d)

theorem not_neverStarts_of_bad {d : ℕ} {v : List ℕ} (h : bad d v = true) : ¬ NeverStarts d v := by
  intro hN
  simp only [bad, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact hN 0 h
  · exact hN 1 h
  · exact hN 2 h

def prevBad : Option ℕ → List ℕ → Bool
  | none, _ => false
  | some d, v => bad d v

/-- Search for a decomposition of `w` into words of `E` in which no boundary is refuted. -/
def parse (E : List (List ℕ)) : ℕ → Option ℕ → List ℕ → Bool
  | 0, _, w => w.isEmpty
  | f + 1, prev, w =>
    w.isEmpty || E.any fun e =>
      e.isPrefixOf w && !prevBad prev e && parse E f e.getLast? (w.drop e.length)

theorem parse_of_splits (E : List (List ℕ)) :
    ∀ (ws : List (List ℕ)) (f : ℕ) (prev : Option ℕ), (∀ w ∈ ws, w ∈ E) → Splits ws →
      (∀ d v rest, prev = some d → ws = v :: rest → NeverStarts d v) → ws.length ≤ f →
      parse E f prev ws.flatten = true
  | [], f, prev, _, _, _, _ => by cases f <;> simp [parse]
  | v :: rest, 0, _, _, _, _, hlen => by simp at hlen
  | v :: rest, f + 1, prev, hE, hsp, hprev, hlen => by
    have ih := parse_of_splits E rest f v.getLast?
      (fun w hw => hE w (List.mem_cons_of_mem _ hw)) hsp.tail
      (by
        intro d v' rest' hd hr
        subst hr
        exact hsp.1 d hd)
      (by simpa using hlen)
    have hpb : prevBad prev v = false := by
      cases prev with
      | none => rfl
      | some d =>
        have hN := hprev d v rest rfl rfl
        cases hb : bad d v with
        | false => simpa [prevBad] using hb
        | true => exact absurd hN (not_neverStarts_of_bad hb)
    unfold parse
    rw [Bool.or_eq_true]
    right
    rw [List.any_eq_true]
    refine ⟨v, hE v (by simp), ?_⟩
    rw [List.flatten_cons, List.drop_left, hpb, ih]
    simp

/-- The witness: an isotope of "Thuselum". -/
def witness : List ℕ := [3, 3, 3, 2, 2, 2, 1, 1, 2]

theorem witness_small : ∀ b ∈ las^[23] witness, Small b := by decide +kernel

theorem witness_parse : parse commonElements 714 none (las^[23] witness) = false := by
  decide +kernel

/-- **The bound 24 cannot be improved**: after 23 steps the word `333222112` is not yet a
splitting concatenation of elements. -/
theorem not_cosmological_23 :
    ¬ ∃ ws : List (List ℕ), (∀ w ∈ ws, IsElement w) ∧ las^[23] witness = ws.flatten ∧
      Splits ws := by
  rintro ⟨ws, hel, hfl, hsp⟩
  have hcommon : ∀ w ∈ ws, w ∈ commonElements := by
    intro w hw
    rcases hel w hw with h | ⟨d, h1, h2, h3, h⟩
    · exact h
    · exfalso
      have hd : d ∈ w := by rcases h with h | h <;> (rw [h]; simp [Pu, Np])
      have : Small d := witness_small d (by rw [hfl]; exact List.mem_flatten.2 ⟨w, hw, hd⟩)
      unfold Small at this
      omega
  have hlen : ws.length ≤ 714 := by
    have h1 : ws.length ≤ ws.flatten.length := by
      have hne : ∀ w ∈ ws, w ≠ [] := fun w hw => (hel w hw).ne_nil
      clear hfl hsp hel hcommon
      induction ws with
      | nil => simp
      | cons w ws ih =>
        have hw : w ≠ [] := hne w (by simp)
        have := ih (fun u hu => hne u (List.mem_cons_of_mem _ hu))
        have hpos : 0 < w.length := List.length_pos_iff.2 hw
        simp only [List.length_cons, List.flatten_cons, List.length_append]
        omega
    have h2 : (las^[23] witness).length = 714 := by decide +kernel
    rw [← hfl, h2] at h1
    exact h1
  have := parse_of_splits commonElements ws 714 none hcommon hsp (by simp) hlen
  rw [← hfl, witness_parse] at this
  exact absurd this (by simp)

end Conway
