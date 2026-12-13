import Conway.Split

/-!
# The local splitting rule

`fires d R` looks at the digit `d` and the first seven digits of the word `R` that follows it.
If it says `true`, then `d` and `R` never interact (`fires_sound`).
`pieces w` cuts a word at every position where the rule fires.
-/

namespace Conway

/-- Local pattern certifying that no derivation of the word starts with 2. -/
def nt : List ℕ → Bool
  | [] => false
  | a :: R =>
    if a = 1 then
      match R with
      | [] => false
      | x :: R' =>
        if x = 1 then
          match R' with
          | [] => false
          | y :: R'' => decide (y = 1) && decide (R''.head? ≠ some 1)
        else decide (R'.head? ≠ some x)
    else if a = 3 then decide (R.head? ≠ some 3) && decide (frl R ≠ 3)
    else if a = 2 then false
    else decide (R.head? ≠ some a) && decide (frl R ≤ 3)

theorem nt_cons (a : ℕ) (R : List ℕ) : nt (a :: R) =
    if a = 1 then
      match R with
      | [] => false
      | x :: R' =>
        if x = 1 then
          match R' with
          | [] => false
          | y :: R'' => decide (y = 1) && decide (R''.head? ≠ some 1)
        else decide (R'.head? ≠ some x)
    else if a = 3 then decide (R.head? ≠ some 3) && decide (frl R ≠ 3)
    else if a = 2 then false
    else decide (R.head? ≠ some a) && decide (frl R ≤ 3) := rfl

theorem frl_one_cons_las (R : List ℕ) (h : R.head? ≠ some 1) : frl (1 :: las R) ≤ 2 := by
  cases R with
  | nil => simp
  | cons e T =>
    have he : e ≠ 1 := by
      intro h1; apply h; simp [h1]
    obtain ⟨rest, hrest⟩ := las_cons_shape e T
    rw [hrest, frl_cons_cons]
    split
    · rename_i h1
      rw [frl_cons_cons, if_neg]
      intro h2
      exact he (h2.symm.trans h1.symm)
    · omega

theorem head?_las_ne (R : List ℕ) (a : ℕ) (h : R = [] ∨ frl R ≠ a) : (las R).head? ≠ some a := by
  cases R with
  | nil => simp
  | cons e T =>
    rw [head?_las_cons]
    rcases h with h | h
    · exact absurd h (by simp)
    · simpa using h

theorem nt_step {v : List ℕ} (h : nt v = true) : v.head? ≠ some 2 ∧ nt (las v) = true := by
  cases v with
  | nil => simp [nt] at h
  | cons a R =>
    rw [nt_cons] at h
    by_cases ha1 : a = 1
    · subst ha1
      rw [if_pos rfl] at h
      refine ⟨by simp, ?_⟩
      cases R with
      | nil => simp at h
      | cons x R' =>
        simp only at h
        by_cases hx1 : x = 1
        · subst hx1
          rw [if_pos rfl] at h
          cases R' with
          | nil => simp at h
          | cons y R'' =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨rfl, hR''⟩ := h
            rw [las_three 1 R'' hR'']
            have hf := frl_one_cons_las R'' hR''
            have hf3 : frl (1 :: las R'') ≠ 3 := by omega
            simp [nt, hf3]
        · rw [if_neg hx1] at h
          simp only [decide_eq_true_eq] at h
          have h1 : (x :: R').head? ≠ some 1 := by simpa using hx1
          rw [las_cons_of_ne 1 (x :: R') h1, las_cons_of_ne x R' h]
          simp [nt, hx1]
    · rw [if_neg ha1] at h
      by_cases ha3 : a = 3
      · subst ha3
        rw [if_pos rfl] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        refine ⟨by simp, ?_⟩
        rw [las_cons_of_ne 3 R h.1]
        have hh : (las R).head? ≠ some 3 := by
          apply head?_las_ne
          by_cases hR : R = []
          · exact Or.inl hR
          · exact Or.inr h.2
        simp [nt, hh]
      · rw [if_neg ha3] at h
        by_cases ha2 : a = 2
        · rw [if_pos ha2] at h; simp at h
        · rw [if_neg ha2] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          refine ⟨by simpa using ha2, ?_⟩
          rw [las_cons_of_ne a R h.1]
          have hh : (las R).head? ≠ some a := by
            apply head?_las_ne
            cases R with
            | nil => exact Or.inl rfl
            | cons e T =>
              right
              have := frl_cons_pos e T
              omega
          simp [nt, ha1, hh]

theorem neverStarts_two_of_nt {v : List ℕ} (h : nt v = true) : NeverStarts 2 v := by
  intro n
  induction n generalizing v with
  | zero => exact (nt_step h).1
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (nt_step h).2

/-- The splitting rule: may we cut between the digit `d` and the following word `R`? -/
def fires (d : ℕ) (R : List ℕ) : Bool :=
  if d = 2 then nt R
  else if d = 1 ∨ d = 3 then
    match R with
    | a :: b :: R' => decide (a = 2) && decide (b = 2) && (R'.isEmpty || nt R')
    | _ => false
  else
    match R with
    | [] => false
    | a :: _ => (decide (a = 1) || decide (a = 2) || decide (a = 3)) && decide (frl R ≤ 3)

theorem head?_iterate_two_two (R' : List ℕ) (h : R' = [] ∨ nt R' = true) (n : ℕ) :
    (las^[n] (2 :: 2 :: R')).head? = some 2 := by
  induction n generalizing R' with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hne : R'.head? ≠ some 2 := by
      rcases h with rfl | h
      · simp
      · exact (nt_step h).1
    rw [las_two 2 R' hne]
    apply ih
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (nt_step h).2

theorem head?_iterate_small (R : List ℕ) (hne : R ≠ []) (hf : frl R ≤ 3) (n : ℕ) (hn : 1 ≤ n) :
    ∃ k, (las^[n] R).head? = some k ∧ 1 ≤ k ∧ k ≤ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  have hne' : las^[m] R ≠ [] := iterate_las_ne_nil hne m
  obtain ⟨e, T, hT⟩ : ∃ e T, las^[m] R = e :: T := by
    cases hl : las^[m] R with
    | nil => exact absurd hl hne'
    | cons e T => exact ⟨e, T, rfl⟩
  refine ⟨frl (las^[m] R), ?_, ?_, ?_⟩
  · rw [hT, head?_las_cons]
  · rw [hT]; exact frl_cons_pos e T
  · cases m with
    | zero => simpa using hf
    | succ m =>
      rw [Function.iterate_succ_apply']
      exact frl_las_le _

/-- **Soundness of the rule**: where it fires, the two sides never interact. -/
theorem fires_sound {d : ℕ} {R : List ℕ} (h : fires d R = true) : NeverStarts d R := by
  unfold fires at h
  by_cases hd2 : d = 2
  · rw [if_pos hd2] at h
    subst hd2
    exact neverStarts_two_of_nt h
  · rw [if_neg hd2] at h
    by_cases hd13 : d = 1 ∨ d = 3
    · rw [if_pos hd13] at h
      cases R with
      | nil => simp at h
      | cons a R =>
        cases R with
        | nil => simp at h
        | cons b R' =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
            List.isEmpty_iff] at h
          obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
          intro n
          rw [head?_iterate_two_two R' h3 n]
          simpa using fun h => hd2 h.symm
    · rw [if_neg hd13] at h
      cases R with
      | nil => simp at h
      | cons a T =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨ha, hf⟩ := h
        intro n
        cases n with
        | zero =>
          simp only [Function.iterate_zero, id_eq, List.head?_cons, ne_eq, Option.some.injEq]
          rintro rfl
          rcases ha with (h1 | h1) | h1
          · exact hd13 (Or.inl h1)
          · exact hd2 h1
          · exact hd13 (Or.inr h1)
        | succ n =>
          obtain ⟨k, hk, hk1, hk3⟩ := head?_iterate_small (a :: T) (by simp) hf (n + 1) (by omega)
          rw [hk]
          simp only [ne_eq, Option.some.injEq]
          rintro rfl
          have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases this with h1 | h1 | h1
          · exact hd13 (Or.inl h1)
          · exact hd2 h1
          · exact hd13 (Or.inr h1)

theorem fires_nil (d : ℕ) : fires d [] = false := by
  unfold fires
  split
  · rfl
  · split <;> rfl

/-- Cut a word at every position where the rule fires. -/
def pieces : List ℕ → List (List ℕ)
  | [] => []
  | d :: R =>
    match pieces R with
    | [] => [[d]]
    | p :: ps => if fires d R then [d] :: p :: ps else (d :: p) :: ps

theorem pieces_cons_of_eq {R : List ℕ} {p : List ℕ} {ps : List (List ℕ)} (h : pieces R = p :: ps)
    (d : ℕ) : pieces (d :: R) = if fires d R then [d] :: p :: ps else (d :: p) :: ps := by
  simp [pieces, h]

theorem flatten_pieces (w : List ℕ) : (pieces w).flatten = w := by
  induction w with
  | nil => rfl
  | cons d R ih =>
    cases hp : pieces R with
    | nil =>
      rw [hp] at ih
      simp only [List.flatten_nil] at ih
      subst ih
      simp [pieces]
    | cons p ps =>
      rw [hp] at ih
      rw [pieces_cons_of_eq hp d]
      split
      · simp only [List.flatten_cons] at ih ⊢
        rw [ih]; rfl
      · simp only [List.flatten_cons] at ih ⊢
        rw [← ih]; rfl

theorem pieces_ne_nil (w : List ℕ) : ∀ p ∈ pieces w, p ≠ [] := by
  induction w with
  | nil => simp [pieces]
  | cons d R ih =>
    cases hp : pieces R with
    | nil => simp [pieces, hp]
    | cons p ps =>
      rw [hp] at ih
      rw [pieces_cons_of_eq hp d]
      split
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · simp
        · exact ih q hq
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · simp
        · exact ih q (List.mem_cons_of_mem _ hq)

theorem pieces_eq_nil_iff {w : List ℕ} : pieces w = [] ↔ w = [] := by
  constructor
  · intro h
    have := flatten_pieces w
    rw [h] at this
    simpa using this.symm
  · rintro rfl; rfl

/-- The pieces of any word split: they evolve independently forever. -/
theorem splits_pieces (w : List ℕ) : Splits (pieces w) := by
  induction w with
  | nil => trivial
  | cons d R ih =>
    cases hp : pieces R with
    | nil => simp [pieces, hp, Splits]
    | cons p ps =>
      rw [hp] at ih
      have hne : ∀ u ∈ p :: ps, u ≠ [] := by
        rw [← hp]; exact pieces_ne_nil R
      rw [pieces_cons_of_eq hp d]
      split
      · rename_i hf
        refine ⟨?_, ih⟩
        intro e he
        simp only [List.getLast?_singleton, Option.some.injEq] at he
        subst he
        have hR : NeverStarts d R := fires_sound hf
        have hfl : (p :: ps).flatten = R := by rw [← hp]; exact flatten_pieces R
        rw [← hfl] at hR
        exact (neverStarts_flatten_iff hne ih d).1 hR
      · cases ps with
        | nil => trivial
        | cons q qs =>
          refine ⟨?_, ih.2⟩
          intro e he
          apply ih.1 e
          have hpne : p ≠ [] := hne p (by simp)
          cases p with
          | nil => exact absurd rfl hpne
          | cons a p' => simpa [List.getLast?_cons_cons] using he

end Conway
