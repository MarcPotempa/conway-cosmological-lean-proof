import Mathlib

/-!
# Look-and-say: basic facts

`las` is the look-and-say ("audioactive") derivation on words of natural numbers.
-/

namespace Conway

/-- Look-and-say derivation: read the word aloud, e.g. `[1,1,1,3] ↦ [3,1,1,3]`
("three ones, one three"). -/
def las : List ℕ → List ℕ
  | [] => []
  | d :: R =>
    match las R with
    | c :: x :: rest => if x = d then (c + 1) :: x :: rest else 1 :: d :: c :: x :: rest
    | _ => [1, d]

/-- Length of the first run of equal digits. -/
def frl : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | d :: e :: R => if d = e then frl (e :: R) + 1 else 1

@[simp] theorem las_nil : las [] = [] := rfl
@[simp] theorem las_singleton (d : ℕ) : las [d] = [1, d] := rfl
@[simp] theorem frl_nil : frl [] = 0 := rfl
@[simp] theorem frl_singleton (d : ℕ) : frl [d] = 1 := rfl

theorem frl_cons_cons (d e : ℕ) (R : List ℕ) :
    frl (d :: e :: R) = if d = e then frl (e :: R) + 1 else 1 := rfl

theorem frl_cons_pos (d : ℕ) (R : List ℕ) : 1 ≤ frl (d :: R) := by
  cases R with
  | nil => simp
  | cons e R => rw [frl_cons_cons]; split <;> omega

theorem frl_cons_of_ne (d : ℕ) (R : List ℕ) (h : R.head? ≠ some d) : frl (d :: R) = 1 := by
  cases R with
  | nil => rfl
  | cons e R =>
    have : d ≠ e := by
      intro he; apply h; simp [he]
    rw [frl_cons_cons, if_neg this]

theorem las_cons_cons {R : List ℕ} {c x : ℕ} {rest : List ℕ} (h : las R = c :: x :: rest) (d : ℕ) :
    las (d :: R) = if x = d then (c + 1) :: x :: rest else 1 :: d :: c :: x :: rest := by
  simp [las, h]

/-- Shape of the derivation of a nonempty word: it starts with the length of the first run and
the first digit. -/
theorem las_cons_shape (d : ℕ) (R : List ℕ) :
    ∃ rest, las (d :: R) = frl (d :: R) :: d :: rest := by
  induction R generalizing d with
  | nil => exact ⟨[], rfl⟩
  | cons e R ih =>
    obtain ⟨rest, hrest⟩ := ih e
    rw [las_cons_cons hrest d, frl_cons_cons]
    by_cases hed : e = d
    · subst hed
      simp
    · have hde : d ≠ e := fun h => hed h.symm
      rw [if_neg hed, if_neg hde]
      exact ⟨_, rfl⟩

theorem las_ne_nil {R : List ℕ} (h : R ≠ []) : las R ≠ [] := by
  cases R with
  | nil => exact absurd rfl h
  | cons d R =>
    obtain ⟨rest, hrest⟩ := las_cons_shape d R
    rw [hrest]; simp

theorem las_eq_nil_iff {R : List ℕ} : las R = [] ↔ R = [] := by
  constructor
  · intro h
    by_contra hne
    exact las_ne_nil hne h
  · rintro rfl; rfl

theorem head?_las_cons (d : ℕ) (R : List ℕ) : (las (d :: R)).head? = some (frl (d :: R)) := by
  obtain ⟨rest, hrest⟩ := las_cons_shape d R
  rw [hrest]; rfl

/-- If the next digit is different, the derivation starts with "one `d`". -/
theorem las_cons_of_ne (d : ℕ) (R : List ℕ) (h : R.head? ≠ some d) :
    las (d :: R) = 1 :: d :: las R := by
  cases R with
  | nil => rfl
  | cons e R =>
    have hed : e ≠ d := by
      intro he; apply h; simp [he]
    obtain ⟨rest, hrest⟩ := las_cons_shape e R
    rw [las_cons_cons hrest d, if_neg hed, hrest]

/-- Two equal digits in front of something different. -/
theorem las_two (d : ℕ) (R : List ℕ) (h : R.head? ≠ some d) :
    las (d :: d :: R) = 2 :: d :: las R := by
  rw [las_cons_cons (las_cons_of_ne d R h) d]; simp

/-- Three equal digits in front of something different. -/
theorem las_three (d : ℕ) (R : List ℕ) (h : R.head? ≠ some d) :
    las (d :: d :: d :: R) = 3 :: d :: las R := by
  rw [las_cons_cons (las_two d R h) d]; simp

/-- The last digit never changes. -/
theorem getLast?_las (R : List ℕ) : (las R).getLast? = R.getLast? := by
  induction R with
  | nil => rfl
  | cons d R ih =>
    cases R with
    | nil => rfl
    | cons e R =>
      obtain ⟨rest, hrest⟩ := las_cons_shape e R
      rw [hrest] at ih
      rw [las_cons_cons hrest d]
      have h1 : (d :: e :: R).getLast? = (e :: R).getLast? := by simp [List.getLast?_cons_cons]
      rw [h1, ← ih]
      split <;> simp [List.getLast?_cons_cons]

/-- Derivation distributes over a concatenation whose parts do not touch with equal digits. -/
theorem las_append (u v : List ℕ) (h : ∀ d, u.getLast? = some d → v.head? ≠ some d) :
    las (u ++ v) = las u ++ las v := by
  induction u with
  | nil => rfl
  | cons d u ih =>
    cases u with
    | nil =>
      have hv : v.head? ≠ some d := h d rfl
      simpa using las_cons_of_ne d v hv
    | cons e u =>
      have h' : ∀ d', (e :: u).getLast? = some d' → v.head? ≠ some d' := by
        intro d' hd'
        apply h d'
        simpa [List.getLast?_cons_cons] using hd'
      have ih' := ih h'
      obtain ⟨rest, hrest⟩ := las_cons_shape e u
      have h2 : las ((e :: u) ++ v) = frl (e :: u) :: e :: (rest ++ las v) := by
        rw [ih', hrest]; rfl
      have h3 : las (d :: ((e :: u) ++ v)) = las (d :: e :: u) ++ las v := by
        rw [las_cons_cons h2 d, las_cons_cons hrest d]
        split <;> rfl
      exact h3

/-- In a derived word `c₁ x₁ c₂ x₂ …` consecutive said digits `xᵢ` differ. -/
def PairOK : List ℕ → Prop
  | _ :: x :: c' :: x' :: r => x ≠ x' ∧ PairOK (c' :: x' :: r)
  | _ => True

theorem pairOK_las (y : List ℕ) : PairOK (las y) := by
  induction y with
  | nil => simp [PairOK]
  | cons d R ih =>
    cases R with
    | nil => simp [PairOK]
    | cons e R =>
      obtain ⟨rest, hrest⟩ := las_cons_shape e R
      rw [hrest] at ih
      rw [las_cons_cons hrest d]
      by_cases hed : e = d
      · rw [if_pos hed]
        cases rest with
        | nil => simp [PairOK]
        | cons c' rest =>
          cases rest with
          | nil => simp [PairOK]
          | cons x' r => simpa [PairOK] using ih
      · rw [if_neg hed]
        exact ⟨fun h => hed h.symm, ih⟩

/-- First run of a word whose first digit is followed by a pair with a different said digit. -/
theorem frl_tail_le_two (x : ℕ) (rest : List ℕ)
    (h : ∀ c' x' r, rest = c' :: x' :: r → x ≠ x') : frl (x :: rest) ≤ 2 := by
  cases rest with
  | nil => simp
  | cons c' rest =>
    cases rest with
    | nil => rw [frl_cons_cons]; split <;> simp
    | cons x' r =>
      have hx : x ≠ x' := h c' x' r rfl
      rw [frl_cons_cons]
      split
      · rename_i h1
        rw [frl_cons_cons, if_neg (fun h2 => hx (h1.trans h2))]
      · omega

theorem frl_le_of_pairOK : ∀ (w : List ℕ), PairOK w → frl w ≤ 3
  | [], _ => by simp
  | [_], _ => by simp
  | c :: x :: rest, h => by
    have h2 : frl (x :: rest) ≤ 2 := by
      apply frl_tail_le_two
      rintro c' x' r rfl
      exact h.1
    rw [frl_cons_cons]
    split <;> omega

/-- **One-day theorem** (head form): a derived word never starts with four equal digits. -/
theorem frl_las_le (y : List ℕ) : frl (las y) ≤ 3 :=
  frl_le_of_pairOK _ (pairOK_las y)

/-- No run of four or more equal digits anywhere. -/
def noQuad : List ℕ → Bool
  | [] => true
  | d :: R => decide (frl (d :: R) ≤ 3) && noQuad R

theorem noQuad_of_pairOK : ∀ (w : List ℕ), PairOK w → noQuad w = true
  | [], _ => rfl
  | [_], _ => by simp [noQuad]
  | [c, x], h => by
    have := frl_le_of_pairOK [c, x] h
    simp [noQuad, this]
  | [c, x, c'], h => by
    have h1 := frl_le_of_pairOK [c, x, c'] h
    have h2 : frl [x, c'] ≤ 3 := by rw [frl_cons_cons]; split <;> simp
    simp [noQuad, h1, h2]
  | c :: x :: c' :: x' :: r, h => by
    have h1 := frl_le_of_pairOK _ h
    have h2 : frl (x :: c' :: x' :: r) ≤ 2 := by
      apply frl_tail_le_two
      rintro c'' x'' r'' heq
      simp only [List.cons.injEq] at heq
      obtain ⟨_, rfl, _⟩ := heq
      exact h.1
    have h3 := noQuad_of_pairOK (c' :: x' :: r) h.2
    have h2' : frl (x :: c' :: x' :: r) ≤ 3 := by omega
    show (decide (frl (c :: x :: c' :: x' :: r) ≤ 3) &&
      (decide (frl (x :: c' :: x' :: r) ≤ 3) && noQuad (c' :: x' :: r))) = true
    rw [h3]; simp [h1, h2']

/-- **One-day theorem**: a derived word has no run of four equal digits. -/
theorem noQuad_las (y : List ℕ) : noQuad (las y) = true :=
  noQuad_of_pairOK _ (pairOK_las y)

theorem noQuad_tail {d : ℕ} {R : List ℕ} (h : noQuad (d :: R) = true) : noQuad R = true := by
  simp [noQuad] at h; exact h.2

theorem frl_le_of_noQuad {w : List ℕ} (h : noQuad w = true) : frl w ≤ 3 := by
  cases w with
  | nil => simp
  | cons d R => simp [noQuad] at h; exact h.1

end Conway
