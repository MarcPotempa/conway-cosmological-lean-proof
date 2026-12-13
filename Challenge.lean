import Mathlib

/-!
# Conway's Cosmological Theorem for the look-and-say sequence

Words are finite lists of natural numbers (any natural number counts as one "digit").
`las` is the look-and-say derivation: `1 ↦ 11 ↦ 21 ↦ 1211 ↦ 111221 ↦ 312211 ↦ …`.

* `cosmological`: for every word `x` and every `n ≥ 24`, the `n`-th derivation of `x` is a
  concatenation of elements (Conway's 92 common elements and the two families of transuranic
  elements) which splits, i.e. the parts never interact again.
* `cosmological_forever`: the same, with "splits" spelled out: all further derivations can be
  computed part by part.
* `not_cosmological_23`: the number 24 cannot be replaced by 23.
* `las_replicate_append`: together with `las [] = []` this characterises `las`.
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

/-- No derivation of `v` starts with the digit `d`. -/
def NeverStarts (d : ℕ) (v : List ℕ) : Prop := ∀ n, (las^[n] v).head? ≠ some d

/-- Consecutive parts of the list never interact. -/
def Splits : List (List ℕ) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => (∀ d, u.getLast? = some d → NeverStarts d v) ∧ Splits (v :: rest)

/-- The 92 common elements, hydrogen first, uranium last. -/
def commonElements : List (List ℕ) := [
  /-  1 H  -/ [2, 2],
  /-  2 He -/ [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2],
  /-  3 Li -/ [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2],
  /-  4 Be -/ [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2],
  /-  5 B  -/ [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2],
  /-  6 C  -/ [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2],
  /-  7 N  -/ [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2],
  /-  8 O  -/ [1, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2],
  /-  9 F  -/ [3, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2],
  /- 10 Ne -/ [1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2],
  /- 11 Na -/ [1, 2, 3, 2, 2, 2, 1, 1, 2],
  /- 12 Mg -/ [3, 1, 1, 3, 3, 2, 2, 1, 1, 2],
  /- 13 Al -/ [1, 1, 1, 3, 2, 2, 2, 1, 1, 2],
  /- 14 Si -/ [1, 3, 2, 2, 1, 1, 2],
  /- 15 P  -/ [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 2],
  /- 16 S  -/ [1, 1, 1, 3, 1, 2, 2, 1, 1, 2],
  /- 17 Cl -/ [1, 3, 2, 1, 1, 2],
  /- 18 Ar -/ [3, 1, 1, 2],
  /- 19 K  -/ [1, 1, 1, 2],
  /- 20 Ca -/ [1, 2],
  /- 21 Sc -/ [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2],
  /- 22 Ti -/ [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 1, 1, 2],
  /- 23 V  -/ [1, 3, 2, 1, 1, 3, 1, 2],
  /- 24 Cr -/ [3, 1, 1, 3, 2],
  /- 25 Mn -/ [1, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 2],
  /- 26 Fe -/ [1, 3, 1, 2, 2, 1, 1, 2],
  /- 27 Co -/ [3, 2, 1, 1, 2],
  /- 28 Ni -/ [1, 1, 1, 3, 3, 1, 1, 2],
  /- 29 Cu -/ [1, 3, 1, 1, 1, 2],
  /- 30 Zn -/ [3, 1, 2],
  /- 31 Ga -/ [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 3, 2],
  /- 32 Ge -/ [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 2, 2, 2],
  /- 33 As -/ [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 2, 1, 1, 2],
  /- 34 Se -/ [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 1, 2],
  /- 35 Br -/ [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2],
  /- 36 Kr -/ [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2],
  /- 37 Rb -/ [1, 3, 2, 1, 1, 2, 2, 1, 1, 2],
  /- 38 Sr -/ [3, 1, 1, 2, 1, 1, 2],
  /- 39 Y  -/ [1, 1, 1, 2, 1, 3, 3],
  /- 40 Zr -/ [1, 2, 3, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 1, 1],
  /- 41 Nb -/ [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 3, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 1, 2, 2, 1],
  /- 42 Mo -/ [1, 3, 2, 1, 1, 3, 2, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 1, 1],
  /- 43 Tc -/ [3, 1, 1, 3, 2, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1],
  /- 44 Ru -/ [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 1, 1],
  /- 45 Rh -/ [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 1, 2, 2, 1],
  /- 46 Pd -/ [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 1, 1],
  /- 47 Ag -/ [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1],
  /- 48 Cd -/ [3, 1, 1, 3, 1, 1, 2, 2, 1, 1],
  /- 49 In -/ [1, 1, 1, 3, 1, 2, 2, 1],
  /- 50 Sn -/ [1, 3, 2, 1, 1],
  /- 51 Sb -/ [3, 1, 1, 2, 2, 2, 1],
  /- 52 Te -/ [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 1, 1],
  /- 53 I  -/ [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1],
  /- 54 Xe -/ [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1],
  /- 55 Cs -/ [1, 3, 2, 1, 1, 3, 2, 1],
  /- 56 Ba -/ [3, 1, 1, 3, 1, 1],
  /- 57 La -/ [1, 1, 1, 3, 1],
  /- 58 Ce -/ [1, 3, 2, 1, 1, 3, 3, 1, 1, 2],
  /- 59 Pr -/ [3, 1, 1, 3, 1, 1, 1, 2],
  /- 60 Nd -/ [1, 1, 1, 3, 1, 2],
  /- 61 Pm -/ [1, 3, 2],
  /- 62 Sm -/ [3, 1, 1, 3, 3, 2],
  /- 63 Eu -/ [1, 1, 1, 3, 2, 2, 2],
  /- 64 Gd -/ [1, 3, 2, 2, 1, 1, 3, 3, 1, 1, 2],
  /- 65 Tb -/ [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2],
  /- 66 Dy -/ [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2],
  /- 67 Ho -/ [1, 3, 2, 1, 1, 3, 2],
  /- 68 Er -/ [3, 1, 1, 3, 1, 1, 2, 2, 2],
  /- 69 Tm -/ [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 3, 1, 1, 2],
  /- 70 Yb -/ [1, 3, 2, 1, 1, 3, 1, 1, 1, 2],
  /- 71 Lu -/ [3, 1, 1, 3, 1, 2],
  /- 72 Hf -/ [1, 1, 1, 3, 2],
  /- 73 Ta -/ [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3],
  /- 74 W  -/ [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3],
  /- 75 Re -/ [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3],
  /- 76 Os -/ [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3],
  /- 77 Ir -/ [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3],
  /- 78 Pt -/ [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3],
  /- 79 Au -/ [1, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3],
  /- 80 Hg -/ [3, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3],
  /- 81 Tl -/ [1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3],
  /- 82 Pb -/ [1, 2, 3, 2, 2, 2, 1, 1, 3],
  /- 83 Bi -/ [3, 1, 1, 3, 3, 2, 2, 1, 1, 3],
  /- 84 Po -/ [1, 1, 1, 3, 2, 2, 2, 1, 1, 3],
  /- 85 At -/ [1, 3, 2, 2, 1, 1, 3],
  /- 86 Rn -/ [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3],
  /- 87 Fr -/ [1, 1, 1, 3, 1, 2, 2, 1, 1, 3],
  /- 88 Ra -/ [1, 3, 2, 1, 1, 3],
  /- 89 Ac -/ [3, 1, 1, 3],
  /- 90 Th -/ [1, 1, 1, 3],
  /- 91 Pa -/ [1, 3],
  /- 92 U  -/ [3]
]

/-- Plutonium isotope with last digit `d`. -/
def Pu (d : ℕ) : List ℕ :=
  [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, d]

/-- Neptunium isotope with last digit `d`. -/
def Np (d : ℕ) : List ℕ :=
  [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, d]

/-- A word is an element: one of the 92 common ones, or a transuranic one whose last digit is
any number other than 1, 2, 3. -/
def IsElement (w : List ℕ) : Prop :=
  w ∈ commonElements ∨ ∃ d, d ≠ 1 ∧ d ≠ 2 ∧ d ≠ 3 ∧ (w = Pu d ∨ w = Np d)

/-- The witness: an isotope of "Thuselum". -/
def witness : List ℕ := [3, 3, 3, 2, 2, 2, 1, 1, 2]

/-- `las` reads off a maximal run: `k` copies of `d`, followed by something that does not start
with `d`, become `k`, `d`, followed by the derivation of the rest. Together with `las [] = []`
this determines `las`. -/
theorem las_replicate_append (k d : ℕ) (R : List ℕ) (h : R.head? ≠ some d) :
    las (List.replicate (k + 1) d ++ R) = (k + 1) :: d :: las R := by
  sorry

/-- **Conway's Cosmological Theorem.** Let `x` be any finite word of natural numbers. After at
least 24 look-and-say steps the word is a concatenation of elements (the 92 common ones and the
transuranic ones) that splits: no part ever interacts with its neighbours again. -/
theorem cosmological (x : List ℕ) (n : ℕ) (hn : 24 ≤ n) :
    ∃ ws : List (List ℕ), (∀ w ∈ ws, IsElement w) ∧ las^[n] x = ws.flatten ∧ Splits ws := by
  sorry

/-- The parts evolve independently forever. -/
theorem cosmological_forever (x : List ℕ) (n : ℕ) (hn : 24 ≤ n) :
    ∃ ws : List (List ℕ), (∀ w ∈ ws, IsElement w) ∧ las^[n] x = ws.flatten ∧
      ∀ m, las^[m] (las^[n] x) = (ws.map (las^[m])).flatten := by
  sorry

/-- **The bound 24 cannot be improved**: after 23 steps the word `333222112` is not yet a
splitting concatenation of elements. -/
theorem not_cosmological_23 :
    ¬ ∃ ws : List (List ℕ), (∀ w ∈ ws, IsElement w) ∧ las^[23] witness = ws.flatten ∧
      Splits ws := by
  sorry

end Conway
