import Conway.Rule

/-!
# Automata reading from the right, and the closure check

A `Dfa` reads a word from its last digit to its first. For two automata `A`, `A'` and a finite
set of keys `t`, `closureCheck A A' t = true` proves:

  for every nonempty word `a` accepted by `A`, every piece of `las a` is accepted by `A'`.
-/

namespace Conway

/-! ## The rule only looks at seven digits -/

theorem frl_take : ∀ (R : List ℕ) (k : ℕ), frl (R.take k) = min (frl R) k
  | [], k => by simp
  | [d], 0 => by simp
  | [d], k + 1 => by simp
  | d :: e :: T, 0 => by simp
  | d :: e :: T, 1 => by
    have := frl_cons_pos d (e :: T)
    simp only [List.take_succ_cons, List.take_zero, frl_singleton]
    omega
  | d :: e :: T, k + 2 => by
    have ih := frl_take (e :: T) (k + 1)
    simp only [List.take_succ_cons] at ih ⊢
    rw [frl_cons_cons, frl_cons_cons]
    split
    · rw [ih]; omega
    · omega

theorem head?_take_succ (R : List ℕ) (k : ℕ) : (R.take (k + 1)).head? = R.head? := by
  cases R <;> simp

theorem nt_take (v : List ℕ) (m : ℕ) : nt (v.take (m + 5)) = nt v := by
  cases v with
  | nil => rfl
  | cons a R =>
    rw [List.take_succ_cons, nt_cons, nt_cons]
    have hf := frl_take R (m + 4)
    have hh := head?_take_succ R (m + 3)
    by_cases ha1 : a = 1
    · rw [if_pos ha1, if_pos ha1]
      cases R with
      | nil => rfl
      | cons x R' =>
        rw [List.take_succ_cons]
        simp only
        by_cases hx1 : x = 1
        · rw [if_pos hx1, if_pos hx1]
          cases R' with
          | nil => rfl
          | cons y R'' =>
            rw [List.take_succ_cons]
            simp only
            rw [head?_take_succ R'' (m + 1)]
        · rw [if_neg hx1, if_neg hx1, head?_take_succ R' (m + 2)]
    · rw [if_neg ha1, if_neg ha1]
      by_cases ha3 : a = 3
      · rw [if_pos ha3, if_pos ha3, hh, hf]
        have : (min (frl R) (m + 4) ≠ 3) ↔ (frl R ≠ 3) := by omega
        simp only [decide_eq_decide.2 this]
      · rw [if_neg ha3, if_neg ha3]
        by_cases ha2 : a = 2
        · rw [if_pos ha2, if_pos ha2]
        · rw [if_neg ha2, if_neg ha2, hh, hf]
          have : (min (frl R) (m + 4) ≤ 3) ↔ (frl R ≤ 3) := by omega
          simp only [decide_eq_decide.2 this]

theorem fires_take (d : ℕ) (R : List ℕ) : fires d (R.take 7) = fires d R := by
  unfold fires
  by_cases hd2 : d = 2
  · rw [if_pos hd2, if_pos hd2]
    exact nt_take R 2
  · rw [if_neg hd2, if_neg hd2]
    by_cases hd13 : d = 1 ∨ d = 3
    · rw [if_pos hd13, if_pos hd13]
      cases R with
      | nil => rfl
      | cons a R =>
        cases R with
        | nil => rfl
        | cons b R' =>
          rw [List.take_succ_cons, List.take_succ_cons]
          simp only
          rw [nt_take R' 0]
          cases R' <;> rfl
    · rw [if_neg hd13, if_neg hd13]
      cases R with
      | nil => rfl
      | cons a T =>
        have hf := frl_take (a :: T) 7
        rw [List.take_succ_cons] at hf ⊢
        simp only
        rw [hf]
        have : (min (frl (a :: T)) 7 ≤ 3) ↔ (frl (a :: T) ≤ 3) := by omega
        simp only [decide_eq_decide.2 this]

/-! ## Automata -/

/-- A deterministic automaton reading words from right to left. State `0` is initial. -/
structure Dfa where
  delta : ℕ → ℕ → Option ℕ
  acc : ℕ → Bool

namespace Dfa

/-- State after reading the whole word from the right (`none` = rejected on the way). -/
def run (A : Dfa) : List ℕ → Option ℕ
  | [] => some 0
  | d :: R => (A.run R).bind (fun q => A.delta q d)

def accOpt (A : Dfa) : Option ℕ → Bool
  | some q => A.acc q
  | none => false

def accepts (A : Dfa) (w : List ℕ) : Bool := A.accOpt (A.run w)

end Dfa

/-- State of `A'` on the first piece of the word, and whether all later pieces are accepted. -/
def scan (A' : Dfa) : List ℕ → Option ℕ × Bool
  | [] => (some 0, true)
  | d :: R =>
    if fires d R then (A'.delta 0 d, (scan A' R).2 && A'.accOpt (scan A' R).1)
    else ((scan A' R).1.bind (fun q => A'.delta q d), (scan A' R).2)

theorem scan_spec (A' : Dfa) (w : List ℕ) :
    match pieces w with
    | [] => scan A' w = (some 0, true)
    | p :: ps => (scan A' w).1 = A'.run p ∧
        ((scan A' w).2 = true → ∀ q ∈ ps, A'.accepts q = true) := by
  induction w with
  | nil => simp [pieces, scan]
  | cons d R ih =>
    cases hp : pieces R with
    | nil =>
      have hR : R = [] := pieces_eq_nil_iff.1 hp
      subst hR
      simp [pieces, scan, fires_nil, Dfa.run]
    | cons p ps =>
      rw [hp] at ih
      simp only at ih
      rw [pieces_cons_of_eq hp d]
      by_cases hf : fires d R = true
      · rw [if_pos hf]
        simp only [scan, if_pos hf]
        refine ⟨by simp [Dfa.run], ?_⟩
        intro h q hq
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.1 hq with rfl | hq
        · unfold Dfa.accepts; rw [← ih.1]; exact h.2
        · exact ih.2 h.1 q hq
      · rw [if_neg hf]
        simp only [scan, if_neg hf]
        refine ⟨by simp [Dfa.run, ih.1], ih.2⟩

/-- All pieces of the word are accepted by `A'`. -/
def allAcc (A' : Dfa) (w : List ℕ) : Bool := (scan A' w).2 && A'.accOpt (scan A' w).1

theorem allAcc_spec (A' : Dfa) (w : List ℕ) (h : allAcc A' w = true) :
    ∀ p ∈ pieces w, A'.accepts p = true := by
  have hs := scan_spec A' w
  cases hp : pieces w with
  | nil => simp
  | cons p ps =>
    rw [hp] at hs
    simp only at hs
    unfold allAcc at h
    simp only [Bool.and_eq_true] at h
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · unfold Dfa.accepts; rw [← hs.1]; exact h.2
    · exact hs.2 h.1 q hq

/-! ## Summary of an already processed suffix -/

structure Summ where
  buf : List ℕ
  q2 : Option ℕ
  ok : Bool
  deriving DecidableEq

def summ (A' : Dfa) (rest : List ℕ) : Summ := ⟨rest.take 7, (scan A' rest).1, (scan A' rest).2⟩

def feed (A' : Dfa) (e : ℕ) (s : Summ) : Summ :=
  if fires e s.buf then ⟨(e :: s.buf).take 7, A'.delta 0 e, s.ok && A'.accOpt s.q2⟩
  else ⟨(e :: s.buf).take 7, s.q2.bind (fun q => A'.delta q e), s.ok⟩

theorem summ_cons (A' : Dfa) (e : ℕ) (rest : List ℕ) :
    summ A' (e :: rest) = feed A' e (summ A' rest) := by
  have ht : (e :: rest).take 7 = (e :: rest.take 7).take 7 := by
    simp [List.take_succ_cons, List.take_take]
  unfold feed summ
  simp only [fires_take]
  by_cases hf : fires e rest = true
  · simp only [scan, if_pos hf, ht]
  · simp only [scan, if_neg hf, ht]

/-! ## The product of `A` with the checker for `A'` -/

structure PS where
  q : ℕ
  c : ℕ
  x : ℕ
  s : Summ
  deriving DecidableEq

def absS (A A' : Dfa) (R : List ℕ) : Option PS :=
  (A.run R).map fun q =>
    match las R with
    | c :: x :: rest => ⟨q, c, x, summ A' rest⟩
    | _ => ⟨q, 0, 0, summ A' []⟩

def stepPS (A A' : Dfa) (d : ℕ) (s : PS) : Option PS :=
  (A.delta s.q d).map fun q' =>
    if s.c = 0 then ⟨q', 1, d, s.s⟩
    else if s.x = d then ⟨q', s.c + 1, s.x, s.s⟩
    else ⟨q', 1, d, feed A' s.c (feed A' s.x s.s)⟩

theorem absS_cons (A A' : Dfa) (d : ℕ) (R : List ℕ) :
    absS A A' (d :: R) = (absS A A' R).bind (stepPS A A' d) := by
  unfold absS
  simp only [Dfa.run]
  cases hr : A.run R with
  | none => rfl
  | some q =>
    simp only [Option.bind_some, Option.map_some]
    cases R with
    | nil =>
      simp only [las_nil, las_singleton, stepPS]
      cases hq : A.delta q d <;> rfl
    | cons e T =>
      obtain ⟨rest, hrest⟩ := las_cons_shape e T
      have hpos := frl_cons_pos e T
      have hc : frl (e :: T) ≠ 0 := by omega
      rw [las_cons_cons hrest d, hrest]
      simp only [stepPS]
      cases hq : A.delta q d with
      | none => rfl
      | some q' =>
        simp only [Option.map_some, Option.some.injEq, if_neg hc]
        by_cases hed : e = d
        · simp only [if_pos hed]
        · simp only [if_neg hed, summ_cons]

def finalOK (A' : Dfa) (s : PS) : Bool :=
  decide (s.c = 0) ||
    ((feed A' s.c (feed A' s.x s.s)).ok && A'.accOpt (feed A' s.c (feed A' s.x s.s)).q2)

theorem finalOK_spec (A A' : Dfa) (R : List ℕ) (hR : R ≠ []) (s : PS)
    (hs : absS A A' R = some s) : finalOK A' s = allAcc A' (las R) := by
  cases R with
  | nil => exact absurd rfl hR
  | cons e T =>
    obtain ⟨rest, hrest⟩ := las_cons_shape e T
    have hpos := frl_cons_pos e T
    unfold absS at hs
    rw [hrest] at hs
    cases hr : A.run (e :: T) with
    | none => rw [hr] at hs; simp at hs
    | some q =>
      rw [hr] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      subst hs
      unfold finalOK
      simp only
      have hc : frl (e :: T) ≠ 0 := by omega
      simp only [hc, decide_false, Bool.false_or]
      rw [← summ_cons, ← summ_cons, hrest]
      rfl

/-! ## Key sets as search trees -/

inductive BT where
  | leaf : BT
  | node : BT → ℕ → BT → BT

namespace BT

def mem : BT → ℕ → Bool
  | leaf, _ => false
  | node l k r, n => if Nat.blt n k then l.mem n else if Nat.blt k n then r.mem n else true

def all (P : ℕ → Bool) : BT → Bool
  | leaf => true
  | node l k r => P k && l.all P && r.all P

theorem all_of_mem {P : ℕ → Bool} {t : BT} (h : t.all P = true) {n : ℕ} (hn : t.mem n = true) :
    P n = true := by
  induction t with
  | leaf => simp [mem] at hn
  | node l k r ihl ihr =>
    simp only [all, Bool.and_eq_true] at h
    unfold mem at hn
    by_cases h1 : Nat.blt n k = true
    · rw [if_pos h1] at hn; exact ihl h.1.2 hn
    · rw [if_neg h1] at hn
      by_cases h2 : Nat.blt k n = true
      · rw [if_pos h2] at hn; exact ihr h.2 hn
      · have h1' : ¬ n < k := by simpa [Nat.blt_eq] using h1
        have h2' : ¬ k < n := by simpa [Nat.blt_eq] using h2
        have : n = k := by omega
        rw [this]; exact h.1.1

end BT

/-! ## Encoding product states as numbers -/

def encBuf : List ℕ → ℕ
  | [] => 0
  | d :: b => d + 8 * encBuf b

def decBuf : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else (n % 8) :: decBuf f (n / 8)

def enc (s : PS) : ℕ :=
  s.q + 1024 * (s.x + 8 * (s.c + 4 * ((if s.s.ok then 1 else 0) + 2 *
    ((match s.s.q2 with | none => 0 | some q => q + 1) + 1024 * encBuf s.s.buf))))

def dec (n : ℕ) : PS :=
  let q := n % 1024
  let n1 := n / 1024
  let x := n1 % 8
  let n2 := n1 / 8
  let c := n2 % 4
  let n3 := n2 / 4
  let ok := n3 % 2
  let n4 := n3 / 2
  let q2 := n4 % 1024
  let b := n4 / 1024
  ⟨q, c, x, ⟨decBuf 7 b, if q2 = 0 then none else some (q2 - 1), decide (ok = 1)⟩⟩

/-! ## The check -/

def syms : List ℕ := [1, 2, 3, 4, 5]

def initPS (A' : Dfa) : PS := ⟨0, 0, 0, summ A' []⟩

def checkKey (A A' : Dfa) (t : BT) (k : ℕ) : Bool :=
  (syms.all fun d =>
    match stepPS A A' d (dec k) with
    | none => true
    | some s' => t.mem (enc s') && decide (dec (enc s') = s'))
  && (!(A.acc (dec k).q) || finalOK A' (dec k))

def closureCheck (A A' : Dfa) (t : BT) : Bool :=
  t.mem (enc (initPS A')) && decide (dec (enc (initPS A')) = initPS A') && t.all (checkKey A A' t)

/-- Soundness of the closure check. -/
theorem closure_sound (A A' : Dfa) (t : BT)
    (hA : ∀ q d, d ∉ syms → A.delta q d = none)
    (h : closureCheck A A' t = true) :
    ∀ a, A.accepts a = true → a ≠ [] → ∀ p ∈ pieces (las a), A'.accepts p = true := by
  unfold closureCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h0'⟩, hall⟩ := h
  have inv : ∀ R s, absS A A' R = some s → ∃ k, t.mem k = true ∧ dec k = s := by
    intro R
    induction R with
    | nil =>
      intro s hs
      have : s = initPS A' := by
        unfold absS at hs
        simp only [Dfa.run, las_nil, Option.map_some, Option.some.injEq] at hs
        exact hs.symm
      subst this
      exact ⟨_, h0, h0'⟩
    | cons d R ih =>
      intro s' hs'
      rw [absS_cons] at hs'
      cases hR : absS A A' R with
      | none => rw [hR] at hs'; simp at hs'
      | some s =>
        rw [hR] at hs'
        simp only [Option.bind_some] at hs'
        obtain ⟨k, hk, rfl⟩ := ih s hR
        have hd : d ∈ syms := by
          by_contra hd
          unfold stepPS at hs'
          rw [hA _ d hd] at hs'
          simp at hs'
        have hck := BT.all_of_mem hall hk
        unfold checkKey at hck
        simp only [Bool.and_eq_true, List.all_eq_true] at hck
        have := hck.1 d hd
        rw [hs'] at this
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨_, this.1, this.2⟩
  intro a ha hne
  unfold Dfa.accepts at ha
  cases hr : A.run a with
  | none => rw [hr] at ha; simp [Dfa.accOpt] at ha
  | some q =>
    rw [hr] at ha
    have hacc : A.acc q = true := ha
    have habs : ∃ s, absS A A' a = some s ∧ s.q = q := by
      unfold absS
      rw [hr]
      simp only [Option.map_some, Option.some.injEq]
      split <;> exact ⟨_, rfl, rfl⟩
    obtain ⟨s, hs, hsq⟩ := habs
    obtain ⟨k, hk, rfl⟩ := inv a s hs
    have hck := BT.all_of_mem hall hk
    unfold checkKey at hck
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hck
    have hfin : finalOK A' (dec k) = true := by
      rcases hck.2 with h1 | h1
      · rw [hsq, hacc] at h1; exact absurd h1 (by simp)
      · exact h1
    rw [finalOK_spec A A' a hne _ hs] at hfin
    exact allAcc_spec A' _ hfin

/-! ## Automata given by packed tables -/

def tabDelta (T : ℕ) (q d : ℕ) : Option ℕ :=
  if d = 0 ∨ 5 < d then none
  else if (T >>> (10 * (q * 5 + (d - 1)))) % 1024 = 0 then none
  else some ((T >>> (10 * (q * 5 + (d - 1)))) % 1024 - 1)

def tabAcc (B : ℕ) (q : ℕ) : Bool := (B >>> q) % 2 == 1

def tabDfa (T B : ℕ) : Dfa := ⟨tabDelta T, tabAcc B⟩

theorem tabDfa_syms (T B : ℕ) : ∀ q d, d ∉ syms → (tabDfa T B).delta q d = none := by
  intro q d hd
  have : d = 0 ∨ 5 < d := by
    simp only [syms, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    omega
  simp [tabDfa, tabDelta, this]

end Conway
