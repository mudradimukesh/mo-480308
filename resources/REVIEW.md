# Mathematical review and Lean handoff | 16 December 2026

[Source index and access gaps](README.md) · [Blueprint](../PART3_BLUEPRINT.md)

This review compares the source files with the listed texts. It does not certify a fresh Lean build. No Lean definitions were changed.

## A. Extenders

[Extenders.lean](../lean/Extenders.lean), lines 80–120. Compare [Corazza, Definition 2.7](Corazza.pdf#page=7). Corazza cites Kanamori (1994), p. 354 for the definition and Lemma 26.1(b),(c) for results about derived extenders. Verify the intended edition before labeling the definition “26.1”.

- Concentration on finite subsets of κ of the right size, completeness, a witness to failure of κ⁺-completeness, and the direction of coherence agree with the ambient-universe formulation. For a transitive model M, specify which sets, families and functions belong to M. An ambient ultrafilter on every subset need not represent a partial premouse extender.
- Line 97 uses κ ≤ λ. State that κ is an initial ordinal and κ < λ, or prove these consequences. The weaker displayed inequality alone does not establish a counterexample. In particular, if λ = κ, coherence and singleton principality force every finite component to be principal, contradicting the failure of κ⁺-completeness.
- Singleton principality gives Corazza’s coverage clause immediately. Prove the reverse implication under the remaining hypotheses before identifying the definitions.
- For normality, use a finite partition to select a fixed witnessing coordinate on a measure-one set, then project to the smaller support. Prove the coordinate lies below the relevant maximum. Treat the empty support separately.
- For countable realization, the code asks for an increasing map on the union of supports. To derive this from an unordered image witness, add all two-element supports with their concentration sets to force injectivity. Injectivity alone does not give the required order. The image of an unordered finite set loses its coordinate labels. Retain the stronger hypothesis explicitly until an equivalence proof is available.

## B. Extender ultrapowers

[Extenders.lean](../lean/Extenders.lean), lines 122–151. See [Steel §2.1](Steel-requested.pdf) and [Corazza pp. 49–50](Corazza.pdf#page=7).

1. Restrict representatives to supports a ⊆ λ. The current unrestricted ExtRep allows E outside λ to change ultMem, ultEq and IsWellFoundedExt without changing IsExtender. Parameterize the representative and relations by λ. Total functions on finite sets are harmless only after proving independence from values outside the concentration set.
2. Prove projection preserves cardinality and bounds. For a ⊆ b ⊆ c and s.card = c.card prove `proj b a (proj c b s) = proj c a s`. The two sorted lists in the outer zip must have equal length. Show first that projecting selects precisely the ranks of the retained support, then compose those rank maps. Include empty and equal supports.
3. Lift every finite tuple of representatives to its union support. Prove invariance under enlargement by coherence and projection composition. Use a common support for three representatives to prove transitivity of equality and compatibility of membership, then form the quotient.
4. Prove Łoś by induction on formulas. Handle the existential case by choosing pointwise witnesses on the measure-one set, with a default elsewhere. For the reverse implication enlarge to include the witness support. For an internal ultrapower justify that the witness function is admissible in the model. Separate the ambient proof from the premouse version.
5. Prove well-foundedness of quotient membership from countable realization, then extensionality, collapse and elementarity of the diagonal map. Keep the existing single-ultrafilter proof as a check.

## C. Jensen hierarchy

[Jensen.lean](../lean/Jensen.lean) contains rudCl_transitive and JA_transitive. Preserve both. The introductory comment still lists transitivity as pending. [Jech, Definition 13.6](Jech-13.pdf#page=4) is the citation for G₁–G₁₀. All ten cases match, including G₉ testing (a,c,b) and G₁₀ testing (b,c,a) for output (a,b,c). G₁₁ is the extra predicate intersection. Use the same nested pair convention throughout.

1. Start with A = ∅. In [Constructible.lean](../lean/Constructible.lean), connect IsDefinableA and DefA to bounded formulas by restricting quantifiers to the domain X. Use parameters in X and the additional input X itself. Handle X = ∅ explicitly.
2. Formalize [Jech, Theorem 13.4](Jech-13.pdf#page=3). Track free-variable order, repeated variables and tuple coding through Boolean operations and bounded projection. Prove DefA ∅ X ⊆ rudCl ∅ (insert X X) for the intended transitive domains.
3. This inclusion alone does not give equality of levels. Prove a reverse bound by showing finite closure steps on L-level inputs occur within finitely many further L stages. Establish both hierarchy inclusions by ordinal induction and use continuity at limits. Check the ordinal arithmetic for ω · α = α, including α = 0. Do not claim equality at every successor. Treat the predicate case separately.
4. Compare the chosen closure with [Schindler–Zeman §1](Schindler-Zeman.pdf#page=6). Document the equivalence needed for the hierarchy separately from any assertion about all rudimentary functions.

## D. Premice

Read [Steel §§2.1–2.2](Steel.pdf#page=6) alongside [Schindler–Zeman §1](Schindler-Zeman.pdf#page=6). Cross-check the exact Mitchell–Steel convention against the missing §§1–2 before freezing definitions.

Record the base language, indexing ordinal, generator and natural length conventions, sequence restrictions at each level, active predicate versus passive sequence, coherence and the initial segment condition. Distinguish a potential premouse from a premouse. Identify the structure used for active type III and squashing. Test the empty sequence and the effect of cutting at an active index. A level with one arbitrary predicate does not by itself encode all these requirements.

## E. Fine structure

Read [Steel §§2.3–2.4](Steel.pdf#page=13) and [Schindler–Zeman §§1–3](Schindler-Zeman-requested.pdf). Continue with [§5 iterated projecta](Schindler-Zeman.pdf#page=32), [§6 standard parameters](Schindler-Zeman.pdf#page=36), [§7 solidity witnesses](Schindler-Zeman.pdf#page=39) and [§8 fine ultrapowers](Schindler-Zeman.pdf#page=42).

Specify the formula hierarchy and allowed parameters first. Define the first projectum, then higher projecta, the parameter order and minimal witnesses. Define the corresponding Skolem hulls, solidity, soundness and cores. Check degree zero, passive structures and the active exceptions separately. Record a source and convention for each Lean declaration. Verify that the conventions used by D and E agree before using them to define M₁.
