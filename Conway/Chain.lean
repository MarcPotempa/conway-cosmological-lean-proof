import Conway.Machine
import Conway.Elements

/-!
# Compounds of accepted words, and the finite language of the last automaton
-/

namespace Conway

/-- `w` is a splitting concatenation of nonempty words accepted by `A`. -/
def Comp (A : Dfa) (w : List ℕ) : Prop :=
  ∃ us : List (List ℕ), us.flatten = w ∧ Splits us ∧ ∀ u ∈ us, u ≠ [] ∧ A.accepts u = true

theorem getLast?_flatten_of_getLast? {L : List (List ℕ)} {pl : List ℕ} (h : L.getLast? = some pl)
    (hne : pl ≠ []) : L.flatten.getLast? = pl.getLast? := by
  obtain ⟨init, rfl⟩ : ∃ init, L = init ++ [pl] := by
    have hL : L ≠ [] := by rintro rfl; simp at h
    refine ⟨L.dropLast, ?_⟩
    have h1 := List.dropLast_append_getLast hL
    have h2 : L.getLast hL = pl := by
      have := List.getLast?_eq_some_getLast hL
      rw [h] at this
      exact (Option.some.inj this).symm
    rw [← h2, h1]
  rw [List.flatten_append]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  exact List.getLast?_append_of_ne_nil _ hne

theorem getLast?_last_piece {w : List ℕ} {pl : List ℕ} (h : (pieces w).getLast? = some pl) :
    pl.getLast? = w.getLast? := by
  have hne : pl ≠ [] := pieces_ne_nil w pl (List.mem_of_getLast? h)
  rw [← getLast?_flatten_of_getLast? h hne, flatten_pieces]

theorem flatten_flatMap_pieces_las (us : List (List ℕ)) :
    (us.flatMap (fun u => pieces (las u))).flatten = (us.map las).flatten := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons, List.flatten_append, List.map_cons, List.flatten_cons, ih,
      flatten_pieces]

theorem splits_flatMap_pieces_las (us : List (List ℕ)) (hne : ∀ u ∈ us, u ≠ []) (h : Splits us) :
    Splits (us.flatMap (fun u => pieces (las u))) := by
  induction us with
  | nil => trivial
  | cons u us ih =>
    have hne' : ∀ w ∈ us, w ≠ [] := fun w hw => hne w (List.mem_cons_of_mem _ hw)
    rw [List.flatMap_cons]
    apply splits_append (splits_pieces _) (ih hne' h.tail)
    intro pl pf hpl hpf d hd
    cases us with
    | nil => simp at hpf
    | cons v rest =>
      have hv : v ≠ [] := hne v (by simp)
      have hlv : las v ≠ [] := las_ne_nil hv
      -- the first piece of the next part
      obtain ⟨ps, hps⟩ : ∃ ps, pieces (las v) = pf :: ps := by
        cases hp : pieces (las v) with
        | nil => exact absurd (pieces_eq_nil_iff.1 hp) hlv
        | cons p ps =>
          rw [List.flatMap_cons, hp] at hpf
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hpf
          subst hpf
          exact ⟨ps, rfl⟩
      -- the last digit of the last piece is the last digit of `u`
      have hd' : u.getLast? = some d := by
        rw [← getLast?_las, ← getLast?_last_piece hpl]; exact hd
      have hNS : NeverStarts d (las v) := (h.1 d hd').las
      have hfl : (pf :: ps).flatten = las v := by rw [← hps]; exact flatten_pieces _
      rw [← hfl] at hNS
      have hne2 : ∀ w ∈ pf :: ps, w ≠ [] := by rw [← hps]; exact pieces_ne_nil _
      have hsp : Splits (pf :: ps) := by rw [← hps]; exact splits_pieces _
      exact (neverStarts_flatten_iff hne2 hsp d).1 hNS

/-- One day: if every piece of the derivation of an accepted word of `A` is accepted by `A'`,
compounds of `A` derive to compounds of `A'`. -/
theorem Comp.step {A A' : Dfa}
    (cert : ∀ a, A.accepts a = true → a ≠ [] → ∀ p ∈ pieces (las a), A'.accepts p = true)
    {w : List ℕ} (h : Comp A w) : Comp A' (las w) := by
  obtain ⟨us, rfl, hsp, hacc⟩ := h
  have hne : ∀ u ∈ us, u ≠ [] := fun u hu => (hacc u hu).1
  refine ⟨us.flatMap (fun u => pieces (las u)), ?_, splits_flatMap_pieces_las us hne hsp, ?_⟩
  · rw [flatten_flatMap_pieces_las, las_flatten us hne hsp]
  · intro p hp
    obtain ⟨u, hu, hpu⟩ := List.mem_flatMap.1 hp
    exact ⟨pieces_ne_nil _ p hpu, cert u (hacc u hu).2 (hacc u hu).1 p hpu⟩

theorem Comp.step_iter {A A' : Dfa}
    (cert : ∀ a, A.accepts a = true → a ≠ [] → ∀ p ∈ pieces (las a), A'.accepts p = true)
    {w : List ℕ} {k : ℕ} (h : Comp A (las^[k] w)) : Comp A' (las^[k + 1] w) := by
  rw [Function.iterate_succ_apply']
  exact h.step cert

/-! ## The language of an automaton without long words -/

theorem Dfa.run_append_some (A : Dfa) (T S : List ℕ) {q : ℕ} (h : A.run (T ++ S) = some q) :
    ∃ q0, A.run S = some q0 := by
  induction T generalizing q with
  | nil => exact ⟨q, h⟩
  | cons d T ih =>
    simp only [List.cons_append, Dfa.run] at h
    cases hr : A.run (T ++ S) with
    | none => rw [hr] at h; simp at h
    | some q1 => exact ih hr

/-- All words `T ++ S` with `|T| < fuel` that are accepted, where `q` is the state after `S`. -/
def wordsFrom (A : Dfa) : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, _ => []
  | f + 1, q, S =>
    (if A.acc q then [S] else []) ++
      syms.flatMap fun d =>
        match A.delta q d with
        | none => []
        | some q' => wordsFrom A f q' (d :: S)

/-- No word can be extended by `fuel` or more digits from state `q`. -/
def deadAfter (A : Dfa) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    syms.all fun d =>
      match A.delta q d with
      | none => true
      | some q' => deadAfter A f q'

theorem length_lt_of_deadAfter (A : Dfa) (hA : ∀ q d, d ∉ syms → A.delta q d = none) :
    ∀ (f : ℕ) (T S : List ℕ) (q q' : ℕ), A.run S = some q → A.run (T ++ S) = some q' →
      deadAfter A f q = true → T.length < f := by
  intro f
  induction f with
  | zero => intro T S q q' _ _ h; simp [deadAfter] at h
  | succ f ih =>
    intro T S q q' hS hTS hdead
    rcases List.eq_nil_or_concat' T with rfl | ⟨T', d, rfl⟩
    · simp
    · have hTS' : A.run (T' ++ (d :: S)) = some q' := by simpa using hTS
      obtain ⟨q1, hq1⟩ := A.run_append_some T' (d :: S) hTS'
      have hq1' : A.delta q d = some q1 := by simpa [Dfa.run, hS] using hq1
      have hd : d ∈ syms := by
        by_contra hd
        rw [hA q d hd] at hq1'; simp at hq1'
      simp only [deadAfter, List.all_eq_true] at hdead
      have := hdead d hd
      rw [hq1'] at this
      have := ih T' (d :: S) q1 q' hq1 hTS' this
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem mem_wordsFrom (A : Dfa) (hA : ∀ q d, d ∉ syms → A.delta q d = none) :
    ∀ (f : ℕ) (T S : List ℕ) (q : ℕ), A.run S = some q → A.accepts (T ++ S) = true →
      T.length < f → (T ++ S) ∈ wordsFrom A f q S := by
  intro f
  induction f with
  | zero => intro T S q _ _ h; simp at h
  | succ f ih =>
    intro T S q hS hacc hlen
    rcases List.eq_nil_or_concat' T with rfl | ⟨T', d, rfl⟩
    · have : A.acc q = true := by simpa [Dfa.accepts, hS, Dfa.accOpt] using hacc
      simp [wordsFrom, this]
    · have hacc' : A.accepts (T' ++ (d :: S)) = true := by simpa using hacc
      obtain ⟨q', hq'⟩ : ∃ q', A.run (T' ++ (d :: S)) = some q' := by
        unfold Dfa.accepts at hacc'
        cases hr : A.run (T' ++ (d :: S)) with
        | none => rw [hr] at hacc'; simp [Dfa.accOpt] at hacc'
        | some q' => exact ⟨q', rfl⟩
      obtain ⟨q1, hq1⟩ := A.run_append_some T' (d :: S) hq'
      have hq1' : A.delta q d = some q1 := by simpa [Dfa.run, hS] using hq1
      have hd : d ∈ syms := by
        by_contra hd
        rw [hA q d hd] at hq1'; simp at hq1'
      have hlen' : T'.length < f := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      have hmem := ih T' (d :: S) q1 hq1 hacc' hlen'
      have heq : T' ++ [d] ++ S = T' ++ (d :: S) := by simp
      rw [heq]
      simp only [wordsFrom, List.mem_append, List.mem_flatMap]
      right
      exact ⟨d, hd, by rw [hq1']; exact hmem⟩

/-- If the automaton dies within `f` digits, its language is the finite list `wordsFrom`. -/
theorem lang_subset (A : Dfa) (hA : ∀ q d, d ∉ syms → A.delta q d = none) (f : ℕ)
    (hdead : deadAfter A f 0 = true) (p : List ℕ) (hp : A.accepts p = true) :
    p ∈ wordsFrom A f 0 [] := by
  obtain ⟨q', hq'⟩ : ∃ q', A.run (p ++ []) = some q' := by
    unfold Dfa.accepts at hp
    cases hr : A.run p with
    | none => rw [hr] at hp; simp [Dfa.accOpt] at hp
    | some q' => exact ⟨q', by simpa using hr⟩
  have hlen := length_lt_of_deadAfter A hA f p [] 0 q' rfl hq' hdead
  have := mem_wordsFrom A hA f p [] 0 rfl (by simpa using hp) hlen
  simpa using this

end Conway
