import Conway.Rule

/-!
# Large digits

Digits other than 1, 2, 3 never arise as counts after the first day, so their actual values do
not matter, only which neighbours are equal. `Sim u v` says that `u` and `v` have the same
pattern: equal small digits at the same places, large digits at the same places, and equal
neighbours at the same places. The relation is preserved by `las`.
-/

namespace Conway

def Small (a : ℕ) : Prop := a = 1 ∨ a = 2 ∨ a = 3

instance (a : ℕ) : Decidable (Small a) := by unfold Small; infer_instance

/-- Two digits correspond: if one of them is small they are equal. -/
def Cl (a b : ℕ) : Prop := (Small a ∨ Small b) → a = b

theorem Cl.symm {a b : ℕ} (h : Cl a b) : Cl b a := fun hs => (h hs.symm).symm

theorem Cl.refl (a : ℕ) : Cl a a := fun _ => rfl

theorem Cl.small_iff {a b : ℕ} (h : Cl a b) : Small a ↔ Small b := by
  constructor
  · intro ha; rw [← h (Or.inl ha)]; exact ha
  · intro hb; rw [h (Or.inr hb)]; exact hb

theorem Cl.eq_small_iff {a b k : ℕ} (h : Cl a b) (hk : Small k) : a = k ↔ b = k := by
  constructor
  · rintro rfl; exact (h (Or.inl hk)).symm
  · rintro rfl; exact h (Or.inr hk)

/-- Same pattern of digits. -/
def Sim : List ℕ → List ℕ → Prop
  | [], [] => True
  | a :: u, b :: v => Cl a b ∧ (u.head? = some a ↔ v.head? = some b) ∧ Sim u v
  | _, _ => False

theorem Sim.symm : ∀ {u v : List ℕ}, Sim u v → Sim v u
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1.symm, h.2.1.symm, Sim.symm h.2.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Sim.eq_nil_left {v : List ℕ} (h : Sim [] v) : v = [] := by
  cases v with
  | nil => rfl
  | cons b v => exact h.elim

theorem Sim.eq_nil_right {u : List ℕ} (h : Sim u []) : u = [] := by
  cases u with
  | nil => rfl
  | cons a u => exact h.elim

theorem Sim.ne_nil {u v : List ℕ} (h : Sim u v) (hv : v ≠ []) : u ≠ [] := by
  rintro rfl; exact hv h.eq_nil_left

theorem Sim.length_eq : ∀ {u v : List ℕ}, Sim u v → u.length = v.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [Sim.length_eq h.2.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Sim.frl_eq : ∀ {u v : List ℕ}, Sim u v → frl u = frl v
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | [a], [b], _ => rfl
  | [_], _ :: _ :: _, h => h.2.2.elim
  | _ :: _ :: _, [_], h => h.2.2.elim
  | a :: a2 :: u, b :: b2 :: v, h => by
    have ih := Sim.frl_eq h.2.2
    have hiff : a = a2 ↔ b = b2 := by
      have := h.2.1
      simp only [List.head?_cons, Option.some.injEq] at this
      constructor
      · intro e; exact (this.1 e.symm).symm
      · intro e; exact (this.2 e.symm).symm
    rw [frl_cons_cons, frl_cons_cons, ih]
    by_cases e : a = a2
    · rw [if_pos e, if_pos (hiff.1 e)]
    · rw [if_neg e, if_neg (fun e' => e (hiff.2 e'))]

theorem small_of_pos_le {k : ℕ} (h1 : 1 ≤ k) (h3 : k ≤ 3) : Small k := by
  unfold Small; omega

/-- `Sim` is preserved by one derivation, provided the left word has no run of four. -/
theorem Sim.derive : ∀ {u v : List ℕ}, Sim u v → noQuad u = true → Sim (las u) (las v)
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | [a], [b], h, _ => by
    show Sim [1, a] [1, b]
    refine ⟨Cl.refl 1, ?_, h.1, by simp, trivial⟩
    simp only [List.head?_cons, Option.some.injEq]
    exact h.1.eq_small_iff (Or.inl rfl)
  | [_], _ :: _ :: _, h, _ => h.2.2.elim
  | _ :: _ :: _, [_], h, _ => h.2.2.elim
  | a :: e :: T, b :: e' :: T', h, hq => by
    have hq' : noQuad (e :: T) = true := noQuad_tail hq
    have ih := Sim.derive h.2.2 hq'
    have hfrl : frl (e :: T) = frl (e' :: T') := Sim.frl_eq h.2.2
    obtain ⟨rest, hrest⟩ := las_cons_shape e T
    obtain ⟨rest', hrest'⟩ := las_cons_shape e' T'
    rw [hrest, hrest', ← hfrl] at ih
    have hiff : e = a ↔ e' = b := by
      have := h.2.1
      simpa only [List.head?_cons, Option.some.injEq] using this
    have hk1 : 1 ≤ frl (e :: T) := frl_cons_pos e T
    have hk3 : frl (e :: T) ≤ 3 := frl_le_of_noQuad hq'
    have hee : Cl e e' := h.2.2.1
    rw [las_cons_cons hrest a, las_cons_cons hrest' b, ← hfrl]
    by_cases hea : e = a
    · rw [if_pos hea, if_pos (hiff.1 hea)]
      -- the run of `a` has length `frl (e :: T) + 1 ≤ 3`
      have hrun : frl (a :: e :: T) = frl (e :: T) + 1 := by
        rw [frl_cons_cons, if_pos hea.symm]
      have hk4 : frl (e :: T) + 1 ≤ 3 := by
        have := frl_le_of_noQuad hq
        omega
      have hs : Small (frl (e :: T) + 1) := small_of_pos_le (by omega) hk4
      refine ⟨Cl.refl _, ?_, ih.2.2⟩
      simp only [List.head?_cons, Option.some.injEq]
      exact hee.eq_small_iff hs
    · rw [if_neg hea, if_neg (fun h' => hea (hiff.2 h'))]
      have hs : Small (frl (e :: T)) := small_of_pos_le hk1 hk3
      refine ⟨Cl.refl 1, ?_, h.1, ?_, ih⟩
      · simp only [List.head?_cons, Option.some.injEq]
        exact h.1.eq_small_iff (Or.inl rfl)
      · simp only [List.head?_cons, Option.some.injEq]
        constructor
        · intro hka; rw [← h.1 (Or.inl (hka ▸ hs))]; exact hka
        · intro hkb; rw [h.1 (Or.inr (hkb ▸ hs))]; exact hkb

theorem iterate_las_noQuad {u : List ℕ} (h : noQuad u = true) (n : ℕ) :
    noQuad (las^[n] u) = true := by
  cases n with
  | zero => exact h
  | succ n => rw [Function.iterate_succ_apply']; exact noQuad_las _

theorem Sim.iterate_las {u v : List ℕ} (h : Sim u v) (hq : noQuad u = true) (n : ℕ) :
    Sim (las^[n] u) (las^[n] v) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.derive (iterate_las_noQuad hq n)

/-- Cutting the left word like the right word. -/
theorem Sim.split_append : ∀ (a' : List ℕ) {w b' : List ℕ}, Sim w (a' ++ b') →
    ∃ a b, w = a ++ b ∧ Sim a a' ∧ Sim b b' ∧
      (∀ d d', a.getLast? = some d → a'.getLast? = some d' →
        Cl d d' ∧ (b.head? = some d ↔ b'.head? = some d'))
  | [], w, b', h => ⟨[], w, rfl, trivial, h, by simp⟩
  | x' :: a'', [], b', h => h.elim
  | x' :: a'', x :: w', b', h => by
    obtain ⟨hcl, hhead, hsim⟩ := h
    obtain ⟨a0, b, rfl, ha0, hb, hbd⟩ := Sim.split_append a'' hsim
    refine ⟨x :: a0, b, rfl, ⟨hcl, ?_, ha0⟩, hb, ?_⟩
    · cases a'' with
      | nil =>
        have := ha0.eq_nil_right
        subst this
        simp
      | cons y' a3 =>
        cases a0 with
        | nil => exact ha0.elim
        | cons y a1 => simpa using hhead
    · intro d d' hd hd'
      cases a'' with
      | nil =>
        have := ha0.eq_nil_right
        subst this
        simp only [List.getLast?_singleton, Option.some.injEq] at hd hd'
        subst hd hd'
        exact ⟨hcl, by simpa using hhead⟩
      | cons y' a3 =>
        cases a0 with
        | nil => exact ha0.elim
        | cons y a1 =>
          apply hbd d d'
          · simpa [List.getLast?_cons_cons] using hd
          · simpa [List.getLast?_cons_cons] using hd'

/-- A splitting boundary on the right word is a splitting boundary on the left word. -/
theorem neverStarts_of_sim {b b' : List ℕ} {d d' : ℕ} (hsim : Sim b b') (hq : noQuad b' = true)
    (hcl : Cl d d') (h0 : b.head? = some d ↔ b'.head? = some d') (h : NeverStarts d' b') :
    NeverStarts d b := by
  intro n
  cases n with
  | zero => exact fun hb => h 0 (h0.1 hb)
  | succ n =>
    intro hb
    have hs : Sim (las^[n + 1] b') (las^[n + 1] b) := hsim.symm.iterate_las hq (n + 1)
    -- the head of the right word is a small count
    have hne' : b' ≠ [] := by
      rintro rfl
      have := hsim.eq_nil_right
      subst this
      simp at h0
      have : las^[n + 1] ([] : List ℕ) = [] := by
        clear hb hs
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply, las_nil]; exact ih
      rw [this] at hb; simp at hb
    obtain ⟨k, hk, hk1, hk3⟩ :=
      head?_iterate_small b' hne' (frl_le_of_noQuad hq) (n + 1) (by omega)
    have hsk : Small k := small_of_pos_le hk1 hk3
    -- compare heads
    cases hl' : las^[n + 1] b' with
    | nil => rw [hl'] at hk; simp at hk
    | cons y' r' =>
      cases hl : las^[n + 1] b with
      | nil => rw [hl] at hb; simp at hb
      | cons y r =>
        rw [hl', hl] at hs
        rw [hl'] at hk
        rw [hl] at hb
        simp only [List.head?_cons, Option.some.injEq] at hk hb
        subst hk hb
        have hyy : y' = y := hs.1 (Or.inl hsk)
        have hdd : y = d' := hcl (Or.inl (hyy ▸ hsk))
        apply h (n + 1)
        rw [hl']
        simp [hyy, hdd]

end Conway
