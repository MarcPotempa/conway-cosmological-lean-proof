import Conway.Main

/-!
# Sanity checks for the definitions

These statements are not needed for the theorem. They show that `las` and the list of elements
are the familiar ones: the first terms of the look-and-say sequence, the decay table of the
92 common elements, and the two-step cycle of the transuranic elements.
-/

namespace Conway

/-- `1, 11, 21, 1211, 111221, 312211, 13112221, …` -/
theorem las_examples :
    las [1] = [1, 1] ∧ las^[2] [1] = [2, 1] ∧ las^[3] [1] = [1, 2, 1, 1] ∧
      las^[4] [1] = [1, 1, 1, 2, 2, 1] ∧ las^[5] [1] = [3, 1, 2, 2, 1, 1] ∧
      las^[6] [1] = [1, 3, 1, 1, 2, 2, 2, 1] := by decide

theorem commonElements_length : commonElements.length = 92 := by decide

theorem commonElements_nodup : commonElements.Nodup := by decide +kernel

/-- Hydrogen is `22` and uranium is `3`. -/
theorem hydrogen_uranium :
    commonElements.head? = some [2, 2] ∧ commonElements.getLast? = some [3] := by decide +kernel

theorem pieces_las_common : ∀ e ∈ commonElements, ∀ p ∈ pieces (las e), p ∈ commonElements := by
  decide +kernel

/-- **The periodic table is closed**: the derivation of a common element is a splitting
concatenation of common elements. -/
theorem common_decay (e : List ℕ) (he : e ∈ commonElements) :
    ∃ ws : List (List ℕ), (∀ w ∈ ws, w ∈ commonElements) ∧ las e = ws.flatten ∧ Splits ws :=
  ⟨pieces (las e), pieces_las_common e he, (flatten_pieces _).symm, splits_pieces _⟩

theorem las_puPre : las puPre ++ [1] = npPre := by decide +kernel

theorem las_npPre :
    las npPre ++ [1] =
      commonElements[71] ++ commonElements[90] ++ commonElements[0] ++ commonElements[19] ++
        puPre := by decide +kernel

/-- Plutonium decays into neptunium. -/
theorem las_Pu (d : ℕ) (hd : d ≠ 1) : las (Pu d) = Np d := by
  rw [Pu_eq, Np_eq, ← las_puPre, las_append puPre [d] (by
    intro e he
    have : e = 1 := by
      have h1 : puPre.getLast? = some 1 := by decide
      rw [h1] at he
      exact (Option.some.inj he).symm
    subst this
    simpa using fun h : d = 1 => hd h)]
  simp

/-- Neptunium decays into hafnium, protactinium, hydrogen, calcium and plutonium. -/
theorem las_Np (d : ℕ) (hd : d ≠ 1) :
    las (Np d) =
      commonElements[71] ++ commonElements[90] ++ commonElements[0] ++ commonElements[19] ++
        Pu d := by
  have h := las_npPre
  rw [Np_eq, Pu_eq, las_append npPre [d] (by
    intro e he
    have : e = 1 := by
      have h1 : npPre.getLast? = some 1 := by decide
      rw [h1] at he
      exact (Option.some.inj he).symm
    subst this
    simpa using fun h : d = 1 => hd h)]
  rw [las_singleton, ← List.append_assoc _ puPre [d], ← h]
  simp

end Conway
