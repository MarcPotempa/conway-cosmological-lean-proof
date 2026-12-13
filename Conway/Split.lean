import Conway.Basic

/-!
# Splitting

A list of words *splits* if its parts never interact: after any number of derivations the
last digit of a part differs from the first digit of the next part.
-/

namespace Conway

/-- No derivation of `v` starts with the digit `d`. -/
def NeverStarts (d : ℕ) (v : List ℕ) : Prop := ∀ n, (las^[n] v).head? ≠ some d

theorem NeverStarts.las {d : ℕ} {v : List ℕ} (h : NeverStarts d v) : NeverStarts d (las v) := by
  intro n
  have := h (n + 1)
  rwa [Function.iterate_succ_apply] at this

theorem NeverStarts.head {d : ℕ} {v : List ℕ} (h : NeverStarts d v) : v.head? ≠ some d := h 0

theorem iterate_las_ne_nil {v : List ℕ} (h : v ≠ []) (n : ℕ) : las^[n] v ≠ [] := by
  induction n generalizing v with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (las_ne_nil h)

theorem getLast?_iterate_las (v : List ℕ) (n : ℕ) : (las^[n] v).getLast? = v.getLast? := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, getLast?_las]

/-- Consecutive parts of the list never interact. -/
def Splits : List (List ℕ) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => (∀ d, u.getLast? = some d → NeverStarts d v) ∧ Splits (v :: rest)

theorem Splits.tail {u : List ℕ} {us : List (List ℕ)} (h : Splits (u :: us)) : Splits us := by
  cases us with
  | nil => trivial
  | cons v rest => exact h.2

theorem head?_flatten_cons {v : List ℕ} (rest : List (List ℕ)) (hv : v ≠ []) :
    (v :: rest).flatten.head? = v.head? := by
  cases v with
  | nil => exact absurd rfl hv
  | cons a v => simp

/-- One derivation step distributes over a splitting list. -/
theorem las_flatten (us : List (List ℕ)) (hne : ∀ u ∈ us, u ≠ []) (h : Splits us) :
    las us.flatten = (us.map las).flatten := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => simp
    | cons v rest =>
      have hv : v ≠ [] := hne v (by simp)
      have hne' : ∀ w ∈ v :: rest, w ≠ [] := fun w hw => hne w (List.mem_cons_of_mem _ hw)
      have ih' := ih hne' h.2
      have hsplit : las (u ++ (v :: rest).flatten) = las u ++ las (v :: rest).flatten := by
        apply las_append
        intro d hd
        rw [head?_flatten_cons rest hv]
        exact (h.1 d hd).head
      calc las (u :: v :: rest).flatten
          = las (u ++ (v :: rest).flatten) := by simp
        _ = las u ++ las (v :: rest).flatten := hsplit
        _ = las u ++ ((v :: rest).map las).flatten := by rw [ih']
        _ = ((u :: v :: rest).map las).flatten := by simp

theorem Splits.map_las {us : List (List ℕ)} (h : Splits us) : Splits (us.map las) := by
  induction us with
  | nil => trivial
  | cons u us ih =>
    cases us with
    | nil => trivial
    | cons v rest =>
      refine ⟨?_, ih h.2⟩
      intro d hd
      rw [getLast?_las] at hd
      exact (h.1 d hd).las

/-- All derivations distribute over a splitting list: the parts evolve independently forever. -/
theorem iterate_las_flatten (us : List (List ℕ)) (hne : ∀ u ∈ us, u ≠ []) (h : Splits us) (n : ℕ) :
    las^[n] us.flatten = (us.map (las^[n])).flatten := by
  induction n generalizing us with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, las_flatten us hne h]
    have hne' : ∀ u ∈ us.map las, u ≠ [] := by
      intro u hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
      exact las_ne_nil (hne w hw)
    rw [ih (us.map las) hne' h.map_las, List.map_map]
    congr 1

/-- Under a splitting, the whole word starts like its first part, forever. -/
theorem neverStarts_flatten_iff {p : List ℕ} {ps : List (List ℕ)}
    (hne : ∀ u ∈ p :: ps, u ≠ []) (h : Splits (p :: ps)) (d : ℕ) :
    NeverStarts d (p :: ps).flatten ↔ NeverStarts d p := by
  have key : ∀ n, (las^[n] (p :: ps).flatten).head? = (las^[n] p).head? := by
    intro n
    rw [iterate_las_flatten _ hne h n, List.map_cons]
    exact head?_flatten_cons _ (iterate_las_ne_nil (hne p (by simp)) n)
  constructor
  · intro hd n; rw [← key n]; exact hd n
  · intro hd n; rw [key n]; exact hd n

theorem splits_append {L1 L2 : List (List ℕ)} (h1 : Splits L1) (h2 : Splits L2)
    (hb : ∀ u v, L1.getLast? = some u → L2.head? = some v →
      ∀ d, u.getLast? = some d → NeverStarts d v) : Splits (L1 ++ L2) := by
  induction L1 with
  | nil => simpa using h2
  | cons u L1 ih =>
    cases L1 with
    | nil =>
      cases L2 with
      | nil => trivial
      | cons v L2 =>
        exact ⟨hb u v rfl rfl, h2⟩
    | cons w L1 =>
      refine ⟨h1.1, ?_⟩
      apply ih h1.2
      intro u' v hu' hv
      apply hb u' v _ hv
      simpa [List.getLast?_cons_cons] using hu'

end Conway
