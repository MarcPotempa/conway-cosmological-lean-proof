import Conway.Certs.All
import Conway.Chain
import Conway.Color

/-!
# Conway's Cosmological Theorem

Every word, after at least 24 look-and-say steps, is a splitting concatenation of the 92 common
elements and the transuranic elements.
-/

namespace Conway

/-! ## The characterisation of `las` -/

/-- `las` reads off a maximal run: `k` copies of `d`, followed by something that does not start
with `d`, become `k`, `d`, followed by the derivation of the rest. Together with `las [] = []`
this determines `las`. -/
theorem las_replicate_append (k d : ℕ) (R : List ℕ) (h : R.head? ≠ some d) :
    las (List.replicate (k + 1) d ++ R) = (k + 1) :: d :: las R := by
  induction k with
  | zero =>
    show las (d :: R) = 1 :: d :: las R
    exact las_cons_of_ne d R h
  | succ k ih =>
    show las (d :: (List.replicate (k + 1) d ++ R)) = _
    rw [las_cons_cons ih d, if_pos rfl]

/-! ## The certificates -/

/-- Every piece of the derivation of a word accepted by `A` is accepted by `A'`. -/
def Cert (A A' : Dfa) : Prop :=
  ∀ a, A.accepts a = true → a ≠ [] → ∀ p ∈ pieces (las a), A'.accepts p = true

theorem cert1 : Cert A1 A2 := closure_sound A1 A2 tree1 A1_syms check1
theorem cert2 : Cert A2 A3 := closure_sound A2 A3 tree2 (tabDfa_syms T2 B2) check2
theorem cert3 : Cert A3 A4 := closure_sound A3 A4 tree3 (tabDfa_syms T3 B3) check3
theorem cert4 : Cert A4 A5 := closure_sound A4 A5 tree4 (tabDfa_syms T4 B4) check4
theorem cert5 : Cert A5 A6 := closure_sound A5 A6 tree5 (tabDfa_syms T5 B5) check5
theorem cert6 : Cert A6 A7 := closure_sound A6 A7 tree6 (tabDfa_syms T6 B6) check6
theorem cert7 : Cert A7 A8 := closure_sound A7 A8 tree7 (tabDfa_syms T7 B7) check7
theorem cert8 : Cert A8 A9 := closure_sound A8 A9 tree8 (tabDfa_syms T8 B8) check8
theorem cert9 : Cert A9 A10 := closure_sound A9 A10 tree9 (tabDfa_syms T9 B9) check9
theorem cert10 : Cert A10 A11 := closure_sound A10 A11 tree10 (tabDfa_syms T10 B10) check10
theorem cert11 : Cert A11 A12 := closure_sound A11 A12 tree11 (tabDfa_syms T11 B11) check11
theorem cert12 : Cert A12 A13 := closure_sound A12 A13 tree12 (tabDfa_syms T12 B12) check12
theorem cert13 : Cert A13 A14 := closure_sound A13 A14 tree13 (tabDfa_syms T13 B13) check13
theorem cert14 : Cert A14 A15 := closure_sound A14 A15 tree14 (tabDfa_syms T14 B14) check14
theorem cert15 : Cert A15 A16 := closure_sound A15 A16 tree15 (tabDfa_syms T15 B15) check15
theorem cert16 : Cert A16 A17 := closure_sound A16 A17 tree16 (tabDfa_syms T16 B16) check16
theorem cert17 : Cert A17 A18 := closure_sound A17 A18 tree17 (tabDfa_syms T17 B17) check17
theorem cert18 : Cert A18 A19 := closure_sound A18 A19 tree18 (tabDfa_syms T18 B18) check18
theorem cert19 : Cert A19 A20 := closure_sound A19 A20 tree19 (tabDfa_syms T19 B19) check19
theorem cert20 : Cert A20 A21 := closure_sound A20 A21 tree20 (tabDfa_syms T20 B20) check20
theorem cert21 : Cert A21 A22 := closure_sound A21 A22 tree21 (tabDfa_syms T21 B21) check21
theorem cert22 : Cert A22 A23 := closure_sound A22 A23 tree22 (tabDfa_syms T22 B22) check22
theorem cert23 : Cert A23 A24 := closure_sound A23 A24 tree23 (tabDfa_syms T23 B23) check23
theorem cert24 : Cert A24 A24 := closure_sound A24 A24 tree24 (tabDfa_syms T24 B24) check24

/-! ## The language of the last automaton -/

def Elem5 (p : List ℕ) : Prop :=
  p ∈ commonElements ∨ p = Pu 4 ∨ p = Pu 5 ∨ p = Np 4 ∨ p = Np 5

instance (p : List ℕ) : Decidable (Elem5 p) := by unfold Elem5; infer_instance

theorem dead24 : deadAfter A24 43 0 = true := by decide +kernel

theorem lang24 : (wordsFrom A24 43 0 []).all (fun p => decide (Elem5 p)) = true := by
  decide +kernel

theorem elem5_of_accepts (p : List ℕ) (hp : A24.accepts p = true) : Elem5 p := by
  have hmem := lang_subset A24 (tabDfa_syms T24 B24) 43 dead24 p hp
  have := List.all_eq_true.1 lang24 p hmem
  exact of_decide_eq_true this

/-! ## From the recoloured word back to the original word -/

theorem Sim.eq_of_small : ∀ {u v : List ℕ}, Sim u v → (∀ b ∈ v, Small b) → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | a :: u, b :: v, h, hs => by
    have e1 : a = b := h.1 (Or.inr (hs b (by simp)))
    have e2 : u = v := Sim.eq_of_small h.2.2 (fun c hc => hs c (List.mem_cons_of_mem _ hc))
    rw [e1, e2]

theorem Sim.eq_of_small_append {a pre : List ℕ} {e : ℕ} (h : Sim a (pre ++ [e]))
    (hpre : ∀ b ∈ pre, Small b) (he : ¬ Small e) : ∃ d, ¬ Small d ∧ a = pre ++ [d] := by
  obtain ⟨a1, b1, rfl, h1, h2, -⟩ := Sim.split_append pre h
  have e1 := h1.eq_of_small hpre
  subst e1
  cases b1 with
  | nil => exact h2.elim
  | cons d r =>
    have hr : r = [] := h2.2.2.eq_nil_right
    subst hr
    exact ⟨d, fun hd => he (h2.1.small_iff.1 hd), rfl⟩

def puPre : List ℕ :=
  [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1]

def npPre : List ℕ :=
  [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1]

theorem Pu_eq (d : ℕ) : Pu d = puPre ++ [d] := rfl
theorem Np_eq (d : ℕ) : Np d = npPre ++ [d] := rfl

theorem puPre_small : ∀ b ∈ puPre, Small b := by decide
theorem npPre_small : ∀ b ∈ npPre, Small b := by decide

theorem common_small : ∀ w ∈ commonElements, ∀ b ∈ w, Small b := by decide +kernel

theorem common_ne_nil : ∀ w ∈ commonElements, w ≠ [] := by decide +kernel

theorem IsElement.ne_nil {w : List ℕ} (h : IsElement w) : w ≠ [] := by
  rcases h with h | ⟨d, -, -, -, h | h⟩
  · exact common_ne_nil w h
  · rw [h]; simp [Pu]
  · rw [h]; simp [Np]

theorem isElement_of_sim {a a' : List ℕ} (h : Sim a a') (he : Elem5 a') : IsElement a := by
  have big : ∀ {pre : List ℕ} {e : ℕ}, Sim a (pre ++ [e]) → (∀ b ∈ pre, Small b) → ¬ Small e →
      ∃ d, d ≠ 1 ∧ d ≠ 2 ∧ d ≠ 3 ∧ a = pre ++ [d] := by
    intro pre e h1 h2 h3
    obtain ⟨d, hd, rfl⟩ := Sim.eq_of_small_append h1 h2 h3
    refine ⟨d, ?_, ?_, ?_, rfl⟩ <;> (intro hd'; exact hd (by unfold Small; omega))
  rcases he with he | rfl | rfl | rfl | rfl
  · left
    rw [h.eq_of_small (common_small a' he)]
    exact he
  · obtain ⟨d, h1, h2, h3, rfl⟩ := big (by rw [← Pu_eq]; exact h) puPre_small (by decide)
    exact Or.inr ⟨d, h1, h2, h3, Or.inl (Pu_eq d).symm⟩
  · obtain ⟨d, h1, h2, h3, rfl⟩ := big (by rw [← Pu_eq]; exact h) puPre_small (by decide)
    exact Or.inr ⟨d, h1, h2, h3, Or.inl (Pu_eq d).symm⟩
  · obtain ⟨d, h1, h2, h3, rfl⟩ := big (by rw [← Np_eq]; exact h) npPre_small (by decide)
    exact Or.inr ⟨d, h1, h2, h3, Or.inr (Np_eq d).symm⟩
  · obtain ⟨d, h1, h2, h3, rfl⟩ := big (by rw [← Np_eq]; exact h) npPre_small (by decide)
    exact Or.inr ⟨d, h1, h2, h3, Or.inr (Np_eq d).symm⟩

theorem noQuad_of_append : ∀ (a : List ℕ) {b : List ℕ}, noQuad (a ++ b) = true → noQuad b = true
  | [], _, h => h
  | _ :: a, _, h => noQuad_of_append a (noQuad_tail h)

/-- A splitting decomposition of the recoloured word into elements gives one of the original
word. -/
theorem transfer : ∀ (us : List (List ℕ)) (w : List ℕ), Sim w us.flatten →
    noQuad us.flatten = true → Splits us → (∀ u ∈ us, u ≠ [] ∧ Elem5 u) →
    ∃ ws : List (List ℕ), ws.flatten = w ∧ Splits ws ∧ ∀ v ∈ ws, IsElement v
  | [], w, hsim, _, _, _ => ⟨[], by simpa using hsim.eq_nil_right.symm, trivial, by simp⟩
  | a' :: rest, w, hsim, hq, hsp, hel => by
    rw [List.flatten_cons] at hsim hq
    obtain ⟨a, b, rfl, ha, hb, hbd⟩ := Sim.split_append a' hsim
    have hel' : ∀ u ∈ rest, u ≠ [] ∧ Elem5 u := fun u hu => hel u (List.mem_cons_of_mem _ hu)
    have hqb : noQuad rest.flatten = true := noQuad_of_append a' hq
    obtain ⟨ws, hws, hsplit, hwel⟩ := transfer rest b hb hqb hsp.tail hel'
    have hael : IsElement a := isElement_of_sim ha (hel a' (by simp)).2
    refine ⟨a :: ws, by rw [List.flatten_cons, hws], ?_, ?_⟩
    · cases ws with
      | nil => trivial
      | cons p ps =>
        refine ⟨?_, hsplit⟩
        intro d hd
        have hne : ∀ u ∈ p :: ps, u ≠ [] := fun u hu => (hwel u hu).ne_nil
        apply (neverStarts_flatten_iff hne hsplit d).1
        rw [hws]
        -- the right-hand word has a corresponding boundary
        have ha' : a' ≠ [] := (hel a' (by simp)).1
        obtain ⟨d', hd'⟩ : ∃ d', a'.getLast? = some d' :=
          ⟨a'.getLast ha', List.getLast?_eq_some_getLast ha'⟩
        obtain ⟨hcl, hhead⟩ := hbd d d' hd hd'
        have hbne : b ≠ [] := by
          rw [← hws]
          intro h0
          have := hne p (by simp)
          simp only [List.flatten_cons, List.append_eq_nil_iff] at h0
          exact this h0.1
        cases rest with
        | nil => exact absurd hb.eq_nil_right hbne
        | cons v' rest2 =>
          have hne' : ∀ u ∈ v' :: rest2, u ≠ [] := fun u hu => (hel' u hu).1
          have hNS : NeverStarts d' (v' :: rest2).flatten :=
            (neverStarts_flatten_iff hne' hsp.2 d').2 (hsp.1 d' hd')
          exact neverStarts_of_sim hb hqb hcl hhead hNS
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hael
      · exact hwel v hv

/-! ## The chain of 24 days -/

theorem chain1 (u : List ℕ) (h : Comp A1 (las^[0] u)) : Comp A2 (las^[1] u) :=
  Comp.step_iter cert1 h
theorem chain2 (u : List ℕ) (h : Comp A2 (las^[1] u)) : Comp A3 (las^[2] u) :=
  Comp.step_iter cert2 h
theorem chain3 (u : List ℕ) (h : Comp A3 (las^[2] u)) : Comp A4 (las^[3] u) :=
  Comp.step_iter cert3 h
theorem chain4 (u : List ℕ) (h : Comp A4 (las^[3] u)) : Comp A5 (las^[4] u) :=
  Comp.step_iter cert4 h
theorem chain5 (u : List ℕ) (h : Comp A5 (las^[4] u)) : Comp A6 (las^[5] u) :=
  Comp.step_iter cert5 h
theorem chain6 (u : List ℕ) (h : Comp A6 (las^[5] u)) : Comp A7 (las^[6] u) :=
  Comp.step_iter cert6 h
theorem chain7 (u : List ℕ) (h : Comp A7 (las^[6] u)) : Comp A8 (las^[7] u) :=
  Comp.step_iter cert7 h
theorem chain8 (u : List ℕ) (h : Comp A8 (las^[7] u)) : Comp A9 (las^[8] u) :=
  Comp.step_iter cert8 h
theorem chain9 (u : List ℕ) (h : Comp A9 (las^[8] u)) : Comp A10 (las^[9] u) :=
  Comp.step_iter cert9 h
theorem chain10 (u : List ℕ) (h : Comp A10 (las^[9] u)) : Comp A11 (las^[10] u) :=
  Comp.step_iter cert10 h
theorem chain11 (u : List ℕ) (h : Comp A11 (las^[10] u)) : Comp A12 (las^[11] u) :=
  Comp.step_iter cert11 h
theorem chain12 (u : List ℕ) (h : Comp A12 (las^[11] u)) : Comp A13 (las^[12] u) :=
  Comp.step_iter cert12 h
theorem chain13 (u : List ℕ) (h : Comp A13 (las^[12] u)) : Comp A14 (las^[13] u) :=
  Comp.step_iter cert13 h
theorem chain14 (u : List ℕ) (h : Comp A14 (las^[13] u)) : Comp A15 (las^[14] u) :=
  Comp.step_iter cert14 h
theorem chain15 (u : List ℕ) (h : Comp A15 (las^[14] u)) : Comp A16 (las^[15] u) :=
  Comp.step_iter cert15 h
theorem chain16 (u : List ℕ) (h : Comp A16 (las^[15] u)) : Comp A17 (las^[16] u) :=
  Comp.step_iter cert16 h
theorem chain17 (u : List ℕ) (h : Comp A17 (las^[16] u)) : Comp A18 (las^[17] u) :=
  Comp.step_iter cert17 h
theorem chain18 (u : List ℕ) (h : Comp A18 (las^[17] u)) : Comp A19 (las^[18] u) :=
  Comp.step_iter cert18 h
theorem chain19 (u : List ℕ) (h : Comp A19 (las^[18] u)) : Comp A20 (las^[19] u) :=
  Comp.step_iter cert19 h
theorem chain20 (u : List ℕ) (h : Comp A20 (las^[19] u)) : Comp A21 (las^[20] u) :=
  Comp.step_iter cert20 h
theorem chain21 (u : List ℕ) (h : Comp A21 (las^[20] u)) : Comp A22 (las^[21] u) :=
  Comp.step_iter cert21 h
theorem chain22 (u : List ℕ) (h : Comp A22 (las^[21] u)) : Comp A23 (las^[22] u) :=
  Comp.step_iter cert22 h
theorem chain23 (u : List ℕ) (h : Comp A23 (las^[22] u)) : Comp A24 (las^[23] u) :=
  Comp.step_iter cert23 h

theorem chain (u : List ℕ) (h : Comp A1 u) : Comp A24 (las^[23] u) :=
  chain23 u (chain22 u (chain21 u (chain20 u (chain19 u (chain18 u (chain17 u (chain16 u (chain15 u (chain14 u (chain13 u (chain12 u (chain11 u (chain10 u (chain9 u (chain8 u (chain7 u (chain6 u (chain5 u (chain4 u (chain3 u (chain2 u (chain1 u (h)))))))))))))))))))))))

/-- From day 24 on the automaton no longer changes. -/
theorem chain_forever (u : List ℕ) (h : Comp A1 u) (m : ℕ) : Comp A24 (las^[m] (las^[23] u)) := by
  induction m with
  | zero => rw [Function.iterate_zero_apply]; exact chain u h
  | succ m ih => exact Comp.step_iter cert24 ih

/-! ## The theorem -/

theorem iterate_las_nil (n : ℕ) : las^[n] ([] : List ℕ) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, las_nil, ih]

/-- **Conway's Cosmological Theorem.** Let `x` be any finite word of natural numbers. After at
least 24 look-and-say steps the word is a concatenation of elements (the 92 common ones and the
transuranic ones) that splits: no part ever interacts with its neighbours again. -/
theorem cosmological (x : List ℕ) (n : ℕ) (hn : 24 ≤ n) :
    ∃ ws : List (List ℕ), (∀ w ∈ ws, IsElement w) ∧ las^[n] x = ws.flatten ∧ Splits ws := by
  by_cases hx : x = []
  · subst hx
    exact ⟨[], by simp, by rw [iterate_las_nil]; rfl, trivial⟩
  obtain ⟨hsim, -⟩ := col_spec (las x)
  generalize hu' : col (las x) = u' at hsim
  have hacc : A1.accepts u' = true := by rw [← hu']; exact base_accepts x hx
  have hune : u' ≠ [] := fun h => las_ne_nil hx (by rw [h] at hsim; exact hsim.eq_nil_right)
  have c0 : Comp A1 u' := ⟨[u'], by simp, trivial, by simpa using ⟨hune, hacc⟩⟩
  have cm := chain_forever u' c0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 23 + 1 := ⟨n - 24, by omega⟩
  have hsplit : las^[m + 23 + 1] x = las^[m] (las^[23] (las x)) := by
    rw [Function.iterate_succ_apply, Function.iterate_add_apply]
  have hsim' : Sim (las^[m + 23] (las x)) (las^[m + 23] u') :=
    hsim.iterate_las (noQuad_las x) (m + 23)
  rw [Function.iterate_add_apply, Function.iterate_add_apply] at hsim'
  obtain ⟨us, hus, husp, huacc⟩ := cm m
  have hq : noQuad us.flatten = true := by
    rw [hus, ← Function.iterate_add_apply]
    show noQuad (las^[m + 22 + 1] u') = true
    rw [Function.iterate_succ_apply']
    exact noQuad_las _
  rw [← hus] at hsim'
  obtain ⟨ws, hws, hwsp, hwel⟩ := transfer us _ hsim' hq husp
    (fun u hu => ⟨(huacc u hu).1, elem5_of_accepts u (huacc u hu).2⟩)
  exact ⟨ws, hwel, by rw [hsplit, hws], hwsp⟩

/-- The parts evolve independently forever. -/
theorem cosmological_forever (x : List ℕ) (n : ℕ) (hn : 24 ≤ n) :
    ∃ ws : List (List ℕ), (∀ w ∈ ws, IsElement w) ∧ las^[n] x = ws.flatten ∧
      ∀ m, las^[m] (las^[n] x) = (ws.map (las^[m])).flatten := by
  obtain ⟨ws, hel, hfl, hsp⟩ := cosmological x n hn
  refine ⟨ws, hel, hfl, fun m => ?_⟩
  rw [hfl]
  exact iterate_las_flatten ws (fun w hw => (hel w hw).ne_nil) hsp m

end Conway
