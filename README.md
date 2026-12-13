# Conway's Cosmological Theorem, machine-checked in Lean 4

**The look-and-say sequence.** Start with `1` and read each term aloud to get the next one:
`1`, `11` ("one 1"), `21` ("two 1s"), `1211`, `111221`, `312211`, `13112221`, ...
J. H. Conway studied this process for arbitrary starting words in *The Weird and Wonderful Chemistry of
Audioactive Decay* (1986/87). He found 92 words, the *common elements* (named hydrogen to uranium), and two
families of *transuranic elements* (plutonium and neptunium, one isotope for each number other than 1, 2, 3),
and stated:

> **Cosmological Theorem.** Every word decays, after a bounded number of steps, into a compound of common and
> transuranic elements. The bound is 24.

"Compound" means a concatenation whose parts never interact again: from then on every part evolves on its own.
Conway's own proof and a second one by M. Guy (which gave the sharp bound 24) were lost. Later proofs relied on
computer programs: Ekhad and Zeilberger (1997, bound 29), Litherland (2003, bound 24), Watkins (2006), Lairez
and Storozhenko (2025, bound 24, with automata).

**Result.** This repository contains a complete Lean 4 / Mathlib proof of the theorem with the sharp bound, for
arbitrary starting words over the natural numbers (no `sorry`, no `native_decide`; axioms: `propext`,
`Quot.sound`, `Classical.choice`):

```lean
theorem Conway.cosmological (x : List ℕ) (n : ℕ) (hn : 24 ≤ n) :
    ∃ ws : List (List ℕ), (∀ w ∈ ws, IsElement w) ∧ las^[n] x = ws.flatten ∧ Splits ws

theorem Conway.cosmological_forever (x : List ℕ) (n : ℕ) (hn : 24 ≤ n) :
    ∃ ws : List (List ℕ), (∀ w ∈ ws, IsElement w) ∧ las^[n] x = ws.flatten ∧
      ∀ m, las^[m] (las^[n] x) = (ws.map (las^[m])).flatten

theorem Conway.not_cosmological_23 :
    ¬ ∃ ws : List (List ℕ), (∀ w ∈ ws, IsElement w) ∧ las^[23] [3,3,3,2,2,2,1,1,2] = ws.flatten ∧ Splits ws
```

Here `las` is one look-and-say step, `IsElement w` says that `w` is one of the 92 common elements or
`Pu d` / `Np d` for some number `d` other than 1, 2, 3, and `Splits ws` says that for neighbouring parts `u`, `v`
the last digit of `u` is never the first digit of a derivation of `v`. All definitions used in the statements are
in [`Challenge.lean`](Challenge.lean) (about 150 lines, most of it the list of elements).

A description of the proof for human readers is in [`paper/conway.pdf`](paper/conway.pdf).

The theorem itself is not new. As far as we could find (searches on 13 December 2026), this is its first
complete verification in a proof assistant. Related formal developments are
[wwylele/LookAndSay](https://github.com/wwylele/LookAndSay) (Lean) and
[CharlesCNorton/conway-verified](https://github.com/CharlesCNorton/conway-verified) (Coq), which formalize the
look-and-say sequence, the decay table of the elements and parts of the splitting theory.

## Idea of the proof

The proof follows the automata approach of Lairez and Storozhenko, rearranged so that the Lean kernel can check
every step.

* **Splitting rule** (`Rule.lean`). A local rule `fires d R` looks at a digit `d` and the next seven digits and
  decides that the word can be cut there. It is proved once and for all that every cut it makes is a real
  split (this is the "sufficient" direction of Conway's Splitting Theorem). `pieces w` cuts a word at all such
  places.
* **Automata** (`Machine.lean`, `Certs/`). For each day `k = 1, ..., 24` there is a finite automaton `A_k`
  (at most 602 states) such that every piece of a `k`-day-old word is accepted by `A_k`. The step from day `k`
  to day `k+1` is a finite check: run `A_k`, the look-and-say transducer, the splitting rule and `A_{k+1}`
  together and verify that no reachable state is bad. The set of reachable states is given as a certificate
  (a search tree of keys, 85 922 in total); the checker is proved correct in Lean (`closure_sound`) and
  evaluated inside the Lean kernel (`by decide +kernel`). A last check shows that `A_24` is stable.
* **Arbitrary digits** (`Sim.lean`, `Color.lean`). Numbers other than 1, 2, 3 never arise as counts after the
  first day, so only the pattern of equal neighbours matters. The first derivation is recoloured with two
  extra letters 4 and 5; a relation `Sim` ("same pattern") is preserved by `las` and carries splittings back.
* **Day 24** (`Chain.lean`, `Main.lean`). The language of `A_24` is finite; enumerating it in the kernel gives
  exactly the 92 common elements and `Pu`, `Np` with last letter 4 or 5.
* **Sharpness** (`Sharp.lean`). The 23rd derivation of `333222112` has 714 digits; a search over all ways to
  cut it into common elements, proved complete, finds none whose cuts all survive two further steps.

`Sanity.lean` contains statements that are not needed for the theorem but tie the definitions to the familiar
objects: the first terms of the sequence, the 92 elements are distinct, the periodic table is closed under decay
(`common_decay`), plutonium decays into neptunium, and neptunium into hafnium, protactinium, hydrogen, calcium
and plutonium. `las_replicate_append` characterises `las`: a maximal run of `k` copies of `d` becomes `k, d`.

## Files

| File | Content |
|---|---|
| `Challenge.lean` | definitions and the four statements with `sorry` (input for Comparator) |
| `Solution.lean` | imports the proof (input for Comparator) |
| `Conway/Basic.lean`, `Split.lean` | `las`, the one-day theorem, splitting |
| `Conway/Rule.lean` | the local splitting rule and its soundness, `pieces` |
| `Conway/Machine.lean` | automata, the closure check and its soundness |
| `Conway/Base.lean`, `Certs/Tables.lean` | the automata `A1` (by a formula) and `A2` ... `A24` (packed tables) |
| `Conway/Certs/Tree*.lean`, `Step*.lean` | the 24 certificates (generated) |
| `Conway/Elements.lean` | the 92 common elements, `Pu`, `Np`, `IsElement` |
| `Conway/Chain.lean`, `Sim.lean`, `Color.lean` | compounds, large digits, day one |
| `Conway/Main.lean`, `Sharp.lean`, `Sanity.lean` | the theorems |
| `Axioms.lean` | prints the axioms used by the main theorems |
| `gen/` | Python programs that compute the automata and write `Certs/` |
| `paper/` | description of the proof (LaTeX source and PDF) |

## Checking

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain `leanprover/lean4:v4.27.0` is selected
by `lean-toolchain`; Mathlib `v4.27.0` is pinned in `lake-manifest.json`).

```
lake exe cache get      # downloads the compiled Mathlib
lake build              # builds the proof and Axioms
```

Most of the build time goes into the certificate files (about 6 minutes in total on a 16-core machine, 53 CPU
minutes).
`Axioms.lean` prints, for each main theorem, `depends on axioms: [propext, Classical.choice, Quot.sound]`.

To check that the theorems are proved with exactly the statements and definitions of `Challenge.lean`, run
[Comparator](https://github.com/leanprover/comparator) with `comparator.json` in this directory. It replays the proof in the
Lean kernel on a single core (about 18 minutes) and ends with `Your solution is okay!`.

The automata and certificates can be recomputed with `python3 gen/gen.py Conway/Certs` (plain Python 3, no
packages).

## What has and has not been checked

* The Lean kernel has checked the proofs. No human has read them line by line.
* Whether the formal statements say what Conway's theorem says is a matter of reading `Challenge.lean`. The
  list of elements was compared with an independent computation (closure of uranium under decay) and with
  the list in the Coq development mentioned above.
* Words are lists of natural numbers; any natural number, including 0 and numbers above 9, counts as a single
  digit.

## References

* J. H. Conway, *The weird and wonderful chemistry of audioactive decay*, Eureka 46 (1986), 5–18; reprinted in
  *Open Problems in Communication and Computation*, Springer 1987.
* S. B. Ekhad, D. Zeilberger, *Proof of Conway's lost cosmological theorem*, Electron. Res. Announc. Amer.
  Math. Soc. 3 (1997), 78–82.
* R. A. Litherland, *Conway's cosmological theorem*, manuscript, 2003.
* K. Watkins, *Abstract interpretation using laziness: proving Conway's lost cosmological theorem*, manuscript,
  2006.
* P. Lairez, A. Storozhenko, *Conway's cosmological theorem and automata theory*, Amer. Math. Monthly 132 (2025),
  arXiv:2409.20341, doi:10.1080/00029890.2025.2549225.

## Authorship

The proof, the programs and this text were produced by Claude Fable 5 (model ID claude-fable-5-2), an AI model
made by Anthropic. Dr. Marc Potempa commissioned the work.

License: Apache 2.0.
