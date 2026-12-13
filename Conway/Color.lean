import Conway.Sim
import Conway.Base

/-!
# Day one: recolouring large digits

For an arbitrary word `x`, the digits of `las x` other than 1, 2, 3 are replaced by 4 and 5 in such
a way that equal neighbours stay equal and different neighbours stay different (`col`).
The result has the same pattern (`Sim`) and is accepted by the base automaton `A1`.
-/

namespace Conway

def colHead (d : ℕ) (S S' : List ℕ) : ℕ :=
  if Small d then d
  else
    match S, S' with
    | e :: _, e' :: _ => if Small e then 4 else if d = e then e' else 9 - e'
    | _, _ => 4

/-- Replace every digit other than 1, 2, 3 by 4 or 5, keeping the pattern of equal neighbours. -/
def col : List ℕ → List ℕ
  | [] => []
  | d :: S => colHead d S (col S) :: col S

theorem col_spec (u : List ℕ) : Sim u (col u) ∧ ∀ a ∈ col u, 1 ≤ a ∧ a ≤ 5 := by
  induction u with
  | nil => exact ⟨trivial, by simp [col]⟩
  | cons d S ih =>
    obtain ⟨hsim, hdig⟩ := ih
    have key : Cl d (colHead d S (col S)) ∧
        (S.head? = some d ↔ (col S).head? = some (colHead d S (col S))) ∧
        (1 ≤ colHead d S (col S) ∧ colHead d S (col S) ≤ 5) := by
      unfold colHead
      by_cases hd : Small d
      · rw [if_pos hd]
        refine ⟨Cl.refl d, ?_, by unfold Small at hd; omega⟩
        cases S with
        | nil => simp [col]
        | cons e T =>
          have hcl : Cl e (colHead e T (col T)) := hsim.1
          simp only [col, List.head?_cons, Option.some.injEq]
          exact hcl.eq_small_iff hd
      · rw [if_neg hd]
        cases S with
        | nil =>
          simp only [col]
          refine ⟨?_, by simp, by omega⟩
          intro h
          rcases h with h | h
          · exact absurd h hd
          · unfold Small at h; omega
        | cons e T =>
          have hcl : Cl e (colHead e T (col T)) := hsim.1
          have hdg := hdig (colHead e T (col T)) (by simp [col])
          simp only [col, List.head?_cons, Option.some.injEq]
          by_cases he : Small e
          · rw [if_pos he]
            have he' : colHead e T (col T) = e := (hcl (Or.inl he)).symm
            refine ⟨?_, ?_, by omega⟩
            · intro h
              rcases h with h | h
              · exact absurd h hd
              · unfold Small at h; omega
            · constructor
              · rintro rfl; exact absurd he hd
              · intro h; rw [he'] at h; unfold Small at he; omega
          · rw [if_neg he]
            have hbig : ¬ Small (colHead e T (col T)) := fun h => he (hcl.small_iff.2 h)
            have h45 : colHead e T (col T) = 4 ∨ colHead e T (col T) = 5 := by
              unfold Small at hbig; omega
            by_cases hde : d = e
            · rw [if_pos hde]
              refine ⟨?_, by simp [hde], hdg⟩
              intro h
              rcases h with h | h
              · exact absurd h hd
              · exact absurd h hbig
            · rw [if_neg hde]
              refine ⟨?_, ?_, by omega⟩
              · intro h
                rcases h with h | h
                · exact absurd h hd
                · unfold Small at h; omega
              · constructor
                · intro h; exact absurd h.symm hde
                · intro h; omega
    refine ⟨⟨key.1, key.2.1, hsim⟩, ?_⟩
    intro a ha
    simp only [col, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact key.2.2
    · exact hdig a ha

/-! ## The base automaton accepts the recoloured word -/

/-- In `c₁ a₁ c₂ a₂ …` (read from the right) consecutive said digits differ. -/
def VOK : List ℕ → Prop
  | [] => True
  | d :: S => VOK S ∧ (S.length % 2 = 0 → ∀ c a2 r, S = c :: a2 :: r → d ≠ a2)

theorem length_las_even (x : List ℕ) : (las x).length % 2 = 0 := by
  induction x with
  | nil => rfl
  | cons d R ih =>
    cases R with
    | nil => simp
    | cons e T =>
      obtain ⟨rest, hrest⟩ := las_cons_shape e T
      rw [hrest] at ih
      rw [las_cons_cons hrest d]
      split
      · simpa using ih
      · simp only [List.length_cons] at ih ⊢
        omega

theorem vok_las (x : List ℕ) : VOK (las x) := by
  induction x with
  | nil => trivial
  | cons d R ih =>
    cases R with
    | nil =>
      show VOK [1, d]
      simp [VOK]
    | cons e T =>
      obtain ⟨rest, hrest⟩ := las_cons_shape e T
      have hlen := length_las_even (e :: T)
      rw [hrest] at ih hlen
      rw [las_cons_cons hrest d]
      have hlen' : rest.length % 2 = 0 := by
        simp only [List.length_cons] at hlen; omega
      by_cases hed : e = d
      · rw [if_pos hed]
        refine ⟨ih.1, ?_⟩
        intro h
        simp only [List.length_cons] at h
        omega
      · rw [if_neg hed]
        refine ⟨⟨ih, ?_⟩, ?_⟩
        · intro _ c a2 r heq
          simp only [List.cons.injEq] at heq
          obtain ⟨_, rfl, _⟩ := heq
          exact fun h => hed h.symm
        · intro h
          simp only [List.length_cons] at h
          omega

def valid : List ℕ → Bool
  | [] => true
  | d :: S => decide (1 ≤ d ∧ d ≤ 5) && valid S &&
      (match S with
       | c :: a2 :: _ => decide (S.length % 2 = 0 → ¬(d = a2 ∧ (d ≤ 3 ∨ c = d)))
       | _ => true)

theorem valid_of_sim : ∀ (u u' : List ℕ), Sim u u' → (∀ a ∈ u', 1 ≤ a ∧ a ≤ 5) → VOK u →
    valid u' = true
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
  | d :: S, d' :: S', h, hdig, hv => by
    have ih := valid_of_sim S S' h.2.2 (fun a ha => hdig a (List.mem_cons_of_mem _ ha)) hv.1
    have hd' := hdig d' (by simp)
    unfold valid
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hd', ih⟩, ?_⟩
    cases S' with
    | nil => rfl
    | cons c' S'' =>
      cases S'' with
      | nil => rfl
      | cons a2' r' =>
        simp only [decide_eq_true_eq]
        intro hlen hbad
        -- the left word has the same shape
        cases S with
        | nil => exact h.2.2.elim
        | cons c S2 =>
          cases S2 with
          | nil => exact h.2.2.2.2.elim
          | cons a2 r =>
            have hlenS : (c :: a2 :: r).length % 2 = 0 := by
              rw [Sim.length_eq h.2.2]; exact hlen
            have hne : d ≠ a2 := hv.2 hlenS c a2 r rfl
            have hcl : Cl d d' := h.1
            have hcl2 : Cl a2 a2' := h.2.2.2.2.1
            have hadj1 : c = d ↔ c' = d' := by
              have := h.2.1
              simpa only [List.head?_cons, Option.some.injEq] using this
            have hadj2 : a2 = c ↔ a2' = c' := by
              have := h.2.2.2.1
              simpa only [List.head?_cons, Option.some.injEq] using this
            obtain ⟨h1, h2⟩ := hbad
            rcases h2 with h2 | h2
            · have hs : Small d' := by unfold Small; omega
              have e1 : d = d' := hcl (Or.inr hs)
              have e2 : a2 = a2' := hcl2 (Or.inr (h1 ▸ hs))
              exact hne (by rw [e1, e2, h1])
            · have e1 : c = d := hadj1.2 h2
              have e2 : a2 = c := hadj2.2 (by rw [← h1, h2])
              exact hne (by rw [e2, e1])

def code : List ℕ → ℕ
  | [] => 0
  | [a] => 2 + 2 * a
  | a :: b :: S => 1 + (S.length % 2) + 2 * (a + 8 * b)

theorem valid_digit {d : ℕ} {S : List ℕ} (h : valid (d :: S) = true) : 1 ≤ d ∧ d ≤ 5 := by
  unfold valid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem valid_tail {d : ℕ} {S : List ℕ} (h : valid (d :: S) = true) : valid S = true := by
  unfold valid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem run_of_valid : ∀ (S : List ℕ), valid S = true → A1.run S = some (code S)
  | [], _ => rfl
  | [d], h => by
    have hd := valid_digit h
    have h0 : ¬ (d = 0 ∨ 5 < d) := by omega
    simp [Dfa.run, A1, baseDelta, code, h0]
  | [d, a], h => by
    have hd := valid_digit h
    have ha := valid_digit (valid_tail h)
    have ih := run_of_valid [a] (valid_tail h)
    have h0 : ¬ (d = 0 ∨ 5 < d) := by omega
    have h1 : (2 + 2 * a - 1) % 2 = 1 := by omega
    have h2 : (2 + 2 * a - 1) / 2 % 8 = a := by omega
    have h3 : ¬ (2 + 2 * a = 0) := by omega
    rw [Dfa.run, ih]
    simp only [Option.bind_some, code]
    show baseDelta (2 + 2 * a) d = _
    unfold baseDelta
    rw [if_neg h0, if_neg h3, if_pos h1, h2]
    simp
  | d :: a :: b :: S3, h => by
    have hd := valid_digit h
    have ha := valid_digit (valid_tail h)
    have hb := valid_digit (valid_tail (valid_tail h))
    have ih := run_of_valid (a :: b :: S3) (valid_tail h)
    have h0 : ¬ (d = 0 ∨ 5 < d) := by omega
    rw [Dfa.run, ih]
    simp only [Option.bind_some, code]
    show baseDelta (1 + S3.length % 2 + 2 * (a + 8 * b)) d = _
    have hp : S3.length % 2 = 0 ∨ S3.length % 2 = 1 := by omega
    have h3 : ¬ (1 + S3.length % 2 + 2 * (a + 8 * b) = 0) := by omega
    unfold baseDelta
    rw [if_neg h0, if_neg h3]
    rcases hp with hp | hp
    · -- even length: the condition of `valid` applies
      have h1 : ¬ ((1 + S3.length % 2 + 2 * (a + 8 * b) - 1) % 2 = 1) := by omega
      have h2 : (1 + S3.length % 2 + 2 * (a + 8 * b) - 1) / 2 % 8 = a := by omega
      have h4 : (1 + S3.length % 2 + 2 * (a + 8 * b) - 1) / 2 / 8 = b := by omega
      have hcond : ¬ (d = b ∧ (d ≤ 3 ∨ a = d)) := by
        unfold valid at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        apply h.2
        simp only [List.length_cons]
        omega
      rw [if_neg h1, h2, h4, if_neg hcond]
      congr 1
      simp only [List.length_cons]
      omega
    · have h1 : (1 + S3.length % 2 + 2 * (a + 8 * b) - 1) % 2 = 1 := by omega
      have h2 : (1 + S3.length % 2 + 2 * (a + 8 * b) - 1) / 2 % 8 = a := by omega
      rw [if_pos h1, h2]
      congr 1
      simp only [List.length_cons]
      omega

theorem accepts_of_valid (S : List ℕ) (hv : valid S = true) (hne : S ≠ [])
    (heven : S.length % 2 = 0) : A1.accepts S = true := by
  unfold Dfa.accepts
  rw [run_of_valid S hv]
  cases S with
  | nil => exact absurd rfl hne
  | cons a S =>
    cases S with
    | nil => simp at heven
    | cons b S3 =>
      simp only [List.length_cons] at heven
      have hp : S3.length % 2 = 0 := by omega
      simp [Dfa.accOpt, A1, baseAcc, code, hp]

/-- **Day one**: the recoloured derivation of any nonempty word is accepted by the base
automaton. -/
theorem base_accepts (x : List ℕ) (hx : x ≠ []) : A1.accepts (col (las x)) = true := by
  obtain ⟨hsim, hdig⟩ := col_spec (las x)
  have hv := valid_of_sim (las x) (col (las x)) hsim hdig (vok_las x)
  apply accepts_of_valid _ hv
  · exact fun h => las_ne_nil hx (by rw [h] at hsim; exact hsim.eq_nil_right)
  · rw [← Sim.length_eq hsim]; exact length_las_even x

end Conway
