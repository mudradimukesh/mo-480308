# Part 3 blueprint: what a faithful Lean statement needs, in build order

[Local PDFs and outstanding sources](resources/README.md) · [A–E review and proof plan](resources/REVIEW.md)

Part 3: *Assume Δ¹₂ determinacy. If T is a c.e. subtheory of M₁, and r is a real such that M₁(r) ⊨ "M₁# does not
exist", is r Δ¹₃ in some countably-coded inner model of T?*

Already built (`lean/`): Δ¹₂ determinacy (`Delta12Determinacy`), inner models (`IsInnerModel`), countably coded
classes (`IsCountablyCoded`), Δ¹₃ in a class (`IsDeltaIn 3`), Gödel numbering (`godelA`), Turing computability
(Mathlib), so "c.e." is `{n | ∃ partial recursive enumeration}` once theories are coded.

Missing: `M₁`, `Th(M₁)`, `M₁(r)`, the sentence "M₁# exists". There is no shortcut: every known characterization of
these objects (Q₃, Π¹₃ singletons, HOD computations) itself presupposes mice. So the inner model theory has to be
formalized. References: Steel, *An outline of inner model theory* (Handbook of Set Theory, 2010) §§2–4 and §7;
Mitchell–Steel, *Fine structure and iteration trees* (1994); Schindler–Zeman, *Fine structure* (Handbook, 2010).

| Step | Definitions | Notes, size estimate |
|---|---|---|
| A | `(κ, λ)`-extenders over a transitive model (systems of ultrafilters `E_a`, `a ∈ [λ]^{<ω}`), normality, coherence | semantic over `ZFSet`; ~300 lines |
| B | Ultrapower `Ult(M, E)` as a structure, its well-foundedness, transitive collapse, the embedding `i_E` | needs Łoś for `LsetA`-structures; ~600 lines |
| C | Jensen's `J`-hierarchy relative to a predicate (`J_α[E]`), rudimentary closure | replaces `L_α[A]` for fine structure; ~500 lines |
| D | Premice (Mitchell–Steel indexing): `J_α^E`, active/passive, initial segment condition, coherence | the central definition; ~800 lines |
| E | Fine structure: Σₙ-definability over premice, projecta `ρₙ`, standard parameters `pₙ`, solidity, soundness, cores | hardest technical layer; ~1500 lines |
| F | Iteration trees on premice: tree order, models `M_α`, extenders, drops, degrees, embeddings; normal trees | ~800 lines |
| G | Branches, iteration strategies, `ω₁`-iterability and `ω₁+1`-iterability (for countable trees) | ~400 lines |
| H | `M₁#(x)` = least sound, ω₁+1-iterable active `x`-premouse projecting to `ω` with a Woodin cardinal below the critical point of its top extender; `M₁(x)` = iterate the top extender of `M₁#(x)` out of the universe; `M₁ = M₁(∅)`; "M₁# exists" as an `Lset`-sentence | needs iterating through all ordinals (class iteration); ~600 lines |
| I | `Th(M₁)` and the final statement | ~100 lines |

Total: several thousand lines of definitions, before any sanity checks. Sanity checks that would make reviewers trust
it: Łoś's theorem for B; ultrapowers by measures agree with Mathlib-style ultraproducts; `J_α = L_α` for
`ω·α = α`; small premice (`0#` as the least active mouse) match the `sharpIn` of chunk 5.

Status (2026-12-16):
- **Step A defined, equivalence checks open** (`lean/Extenders.lean`): `IsExtender E κ λ` with concentration, κ-completeness, triviality below κ,
  non-κ⁺-completeness, coherence along projections `proj`, normality, well-foundedness. Compare Corazza Def. 2.7 and verify Kanamori §26 in the intended edition. Checked: `proj b b s = s`.
- **Step B mostly done** (`lean/Extenders.lean`): ultrapowers `Ult U N` of any structure by any ultrafilter, the
  diagonal embedding is elementary by Łoś (proved, packaged as a Mathlib `ElementaryEmbedding`); principal
  ultrafilters give an onto embedding (proved). Extender ultrapower `Ult(V, E)` given by its equality and membership
  relations on representatives, and `IsWellFoundedExt E`. Checked: equality is reflexive. Still to do: the
  restriction of supports to λ, projection composition, quotient structure and Łoś for extender ultrapowers; ultrapowers of premice (partial extenders).
- **Step C done as definitions** (`lean/Jensen.lean`): Gödel operations G₁–G₁₀ (Jech Def. 13.6) plus predicate intersection,
  rudimentary closure `rudCl`, Jensen's `J_α[A]`. Checked: closure contains `X`, is closed under every operation
  (pairs, `x ∩ A`), `J_β ∈ J_{β+1}`, levels increase, **the rudimentary closure of a transitive set is transitive
  and every level `J_α[A]` is transitive** (`rudCl_transitive`, `JA_transitive`). Still to prove: `J_α = L_α` when
  `ω·α = α` (needs Gödel's normal form theorem: definable subsets of `J_α` are obtained by rudimentary functions).
- **Step D, first layer done** (`lean/Premice.lean`, from Steel §§2.1–2.2 in `resources/`): Σ₀ formulas and
  Σ₀-elementary embeddings between transitive sets; rudimentary closure; finite sets of ordinals and `[κ]^m`;
  **extenders over a model exactly as Steel's Def. 2.1** (derived from a nontrivial Σ₀-elementary `j : M → N` with
  `κ = crit(j)`, `λ < j(κ)`); acceptability (Def. 2.3); extender sequences, `J_α^E`, active/passive (Defs. 2.6–2.7);
  amenability (Def. 2.8). Checked: `finZ` lists the right ordinals; a bounded formula is Σ₀ and an unbounded one is
  not; `J_0^E = ∅`. For premice, Steel's Def. 2.1 replaces the Kanamori-style `IsExtender` of `Extenders.lean`.
- **Step D, second layer done** (`lean/Premice2.lean`, Steel pp. 7–9, Defs. 2.2, 2.7): "almost every" for `E_c`;
  `[κ]^m` as a set; representatives `(a, f)` of `Ult(M, E)` with `f ∈ M`; equality and membership of the internal
  ultrapower via `f_{a,a∪b}`; the representatives of `i_E(x)` and of ordinals `ξ` (`[{ξ}, id]`); generators;
  `κ^{+M}`; the support `ν(E)`; premouse types I/II/III. Checked: "a.e." is monotone; ultrapower equality is
  reflexive and symmetric; types I and III exclude each other.
- **Step D, open:** the projection-composition lemma (REVIEW B.2) and compatibility of `E` (derived from Def. 2.1),
  which give transitivity of ultrapower equality and the quotient `Ult(M, E)`; Σ₀-Łoś and the canonical embedding;
  then trivial completion, type Z, coherence and the initial segment condition (Def. 2.4), and the amenable code
  of Lemma 2.9. Check Mitchell–Steel §§1–2 for indexing before freezing Def. 2.4.
- Steps E–I remain open. For E: Schindler–Zeman §§1–3 and §§5–8 (local drafts in `resources/`).
