# mo-480308: Δ¹₃ reals in transitive models — research notes

[Part 3 source guide](resources/README.md) · [Review and proof obligations for A–E](resources/REVIEW.md) (16 December 2026)

Goal: a faithful Lean statement of the MathOverflow question 480308 (Left to Solve problem `mo-480308`), built from
Mathlib v4.33.1 (the Left to Solve pin). Everything is in `lean/`; compile in order with `lean/lc.sh <Module>`.
Every file compiles with no `sorry`.

## The question (three parts)
1. Consistency strength of ZFC + "some real r is not Δ¹₃ in any transitive model of ZFC\P" (guess: a Woodin cardinal).
2. If every real has a sharp, is every real r with 0# ∉ L[r] Δ¹₃ (and even computable from 0#) in some transitive
   model of ZFC + V = L[0#]?
3. Assume Δ¹₂ determinacy. If T is a c.e. subtheory of M₁ and M₁(r) ⊨ "M₁# does not exist", is r Δ¹₃ in some
   countably-coded inner model of T?

## Chunk log
| # | File | Content | Sanity checks proved |
|---|---|---|---|
| 1 | `SetLang.lean` | language `Lset` (∈); all ZFC axioms and the schemes; `ZFC`, `ZFCminus` (Gitman–Hamkins–Johnstone: collection + well-ordering), `ZFCminusRepl` | `SetLangModel.lean`: Lean's universe `ZFSet` satisfies all three theories |
| 2 | `Models.lean` | classes as structures (`Elts W`), `IsTransitiveModel`, numerals, `isNat`, `IsOmegaModel` | numerals in `ZFSet` are the finite ordinals; `isNat` defines exactly `ω` in `ZFSet` |
| 3 | `Analytical.lean` | reals, formulas of second-order arithmetic (`SOA`), Σ¹ₙ/Π¹ₙ, reals of a class, `IsDeltaIn n W r` | `∅` and the even numbers are Δ¹ₙ in every class |
| 4 | `Constructible.lean` | language `LsetA` (∈ + predicate), `Def_A`, `L_α[A]`, `L[A]`, `L`, height `o(M)`, `V = L[A]` for transitive sets | `X ∈ Def(X)`, `X ⊆ Def(X)` for transitive `X`, levels increase and are transitive, `L_β ∈ L_{β+1}` |
| 5 | `Sharps.lean` | set-coded functions and bijections; cardinals, `ℵₙ`, `ℵ_ω` computed in a transitive class; Gödel numbering of formulas; `sharpIn W A` (A# computed in W); `SharpExistsIn W A`; reals as sets; Turing reducibility | `realOf ∘ realToSet = id`; reals ⊆ ω; every real is computable from itself |
| 6 | `Woodin.lean` | elementary embeddings `j : V → M`; critical points; `IsWoodin δ`; games, strategies, determinacy; boldface Σ¹ₙ/Π¹ₙ sets of reals; `Delta12Determinacy` | plays follow the strategies; the empty game is determined |
| 8 | `Statements.lean` | **Part 2 stated in full** (`Part2`, and `Part2Strong` with "computable from 0#"); inner models; countably coded classes | `Part2Strong → Part2` |

`mo-480308.lean` (top level) is the single-file statement in the Left to Solve template (`import Mathlib`, namespace
`OMA.S_mo_480308`, `theorem main : Part2.{0} := by sorry`), built by `lean/assemble_mo.py`. Its compiled twin with
explicit Mathlib imports is `lean/Single.lean` (compiles, no errors). It passes guard-style static checks (no banned
words, commands or options; one `sorry`). Not yet compiled against the full `import Mathlib` (the full Mathlib build
is not available in the workspace); name clashes there are unlikely but possible.

## Design decisions (to be reviewed)
- **ZFC\P.** Two readings are kept: `ZFCminus` (collection + well-ordering principle, the standard ZFC⁻ of
  Gitman–Hamkins–Johnstone 2016) and `ZFCminusRepl` (power set deleted). The final statement must pick one; in
  descriptive set theory "ZFC\P" models are usually required to satisfy collection.
- **Δ¹ₙ in a class.** Interpreted through second-order arithmetic over the reals of the class, with standard number
  quantifiers. Correct for transitive models and inner models (number quantifiers are absolute there). Not used
  for non-standard ω-models (those need the ω-model machinery of chunk 2).
- **V = L[A] for a transitive set.** Stated as `M = L_{o(M)}[A]`, which is equivalent to `M ⊨ V = L[A]` for
  transitive models of ZF⁻ by absoluteness of the L[A] hierarchy. A literal first-order sentence "V = L[A]" would
  need syntax coded inside set theory (see "Hard parts").
- **0# in a model.** Part 2 must use the model's own 0# (a countable transitive model can believe some real is 0#
  without it being the true 0#; otherwise the question would have a trivial negative answer by forcing). So sharps
  are defined relative to a transitive class `W` (cardinals, ℵₙ and L computed in `W`), with `W = V` for the
  hypothesis "every real has a sharp" and for "0# ∉ L[r]".

## Status of the three parts
- **Part 2: stated.** Remaining review questions: (i) the reading of "(and even computable from 0#)" (two versions
  are given); (ii) "0# exists" inside M uses Kanamori Thm 21.1(c) and "0#" inside M uses Jech's
  `{φ : L_{ℵ_ω} ⊨ φ[ℵ₁..ℵₙ]}`; both citations should be double-checked against the books; (iii) universe level 0.
- **Part 3: partly expressible.** Done: Δ¹₂ determinacy, inner models, countably coded inner models, Δ¹₃ in a class.
  Missing: `M₁`, its theory (for "T is a c.e. subtheory of M₁"), `M₁(r)` and the sentence "M₁# exists".
- **Part 1: not yet expressible** (needs chunk 9 below).

## Chunk 7 (missing): M₁, M₁#, M₁(r) — what has to be formalized
References: J. Steel, *An outline of inner model theory* (Handbook of Set Theory, 2010), §§2–4; W. Mitchell and
J. Steel, *Fine structure and iteration trees* (1994); D. Martin and J. Steel, *Iteration trees* (1994).
1. Extenders `(κ, λ)` and their ultrapowers (fine-structural: ultrapowers of premice by extenders on their sequence).
2. Premice: models `J_α[E]` of an extender sequence with the coherence and initial-segment conditions
   (Mitchell–Steel indexing); active/passive; the fine structure: projecta `ρₙ`, standard parameters, soundness.
3. Iteration trees (normal trees on a premouse), cofinal branches, iteration strategies, `ω₁+1`-iterability.
4. `M₁#` = the least sound, `ω₁+1`-iterable active premouse projecting to `ω` that has a Woodin cardinal below the
   critical point of its top extender; `M₁` = the proper class model obtained by iterating the top extender of
   `M₁#` through the ordinals; `M₁#(r)`, `M₁(r)` relativized to a real `r`; "`M₁# exists`" as a sentence.
5. `Th(M₁)` (sentences true in `(M₁, ∈)`), and "c.e. subtheory" via the Gödel numbering of chunk 5.
Estimate: this is the core of formal inner model theory; even the definitions are thousands of lines, and nothing
of it exists in Mathlib or (as far as known) in any proof assistant. It is the main obstacle to Part 3.

## Chunk 9 (missing): arithmetization, for Part 1
"Consistency strength" compares first-order theories: Part 1 asks which `T` makes `Con(ZFC + σ) ↔ Con(T)` true,
with σ = "some real is not Δ¹₃ in any transitive model of ZFC\P" (conjecturally T = ZFC + a Woodin cardinal).
Needed: (1) σ as an `Lset` sentence, which needs formulas coded as sets and the satisfaction relation for set
models defined by an `Lset` formula; (2) "there is a Woodin cardinal" as an `Lset` sentence (extender form);
(3) a decision on the metatheory: `Con(T)` as `T.IsSatisfiable` inside Lean (Lean proves more than ZFC, so the
equivalence should ideally be proved in a weak base theory; a Lean-internal biconditional is a weaker claim).

## Hard parts ahead
- Part 1 is about consistency strength. Stating it needs (a) the sentence "some real is not Δ¹₃ in any transitive
  model of ZFC\P" as a first-order sentence of set theory, i.e. satisfaction for set models coded inside set theory,
  and (b) "ZFC + there is a Woodin cardinal" as a first-order theory. That is an arithmetization project of its own.
- Part 3 needs M₁ and M₁# (fine structure, iteration trees, iterability). Formal inner model theory barely exists.
