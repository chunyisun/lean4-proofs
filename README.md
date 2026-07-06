# Lean 4 Proofs

Formal mathematics in Lean 4 by Chunyi (Jean) Sun. PhD in Mathematics (Yale, geometric group theory and mapping class groups, advised by Yair Minsky).

I started Lean 4 with the Natural Number Game on June 26, 2026. The proofs here reflect roughly two weeks of focused work, building on a PhD-level mathematical background rather than prior formal verification experience. Everything below compiles against a current Mathlib.

## Independent extensions

### Cosine Taylor bounds: `cos_bound_4` and `cos_bound_2k`

`CosineTaylorBounds/CosBound.lean`

Kevin Buzzard's 2024 Formalising Mathematics notes remarked that no direct proof of `0.54 < Real.cos 1 < 0.55` existed in Mathlib at the time. Mathlib has `Complex.cos_bound`, a degree-2 Taylor bound with error constant 5/96, which is not sharp enough to separate cos 1 from 0.54.

This file closes that gap in three stages:

1. **`Complex.cos_bound_4`**: a degree-4 Taylor bound with error constant 7/4320, proved by the same method as Mathlib's degree-2 version (decompose cos into exponentials, apply `Complex.exp_bound` to each half).
2. **`Complex.cos_bound_2k`**: the general even-degree bound. For any k, the error after the degree-2k partial sum is at most `‖x‖^(2k+2) * ((2k+3) / ((2k+2)! * (2k+2)))`. At k = 1 this recovers Mathlib's 5/96 constant and at k = 2 it recovers the 7/4320 constant from `cos_bound_4`, which served as a sanity check on the general formula. The proof required an induction on the partial sums (`cos_bound_partial_sum`) relating the cosine Taylor series to the two exponential series, with separate lemmas showing the odd-index terms cancel in pairs and the even-index terms produce the alternating signs.
3. **`Real.cos_bound_4`** and the target inequality `0.54 < Real.cos 1 < 0.55`, transferred from the complex bound.

### Squeeze theorem for sequences

`SqueezeTheorem/SqueezeTheorem.lean`

A self-contained epsilon-N proof that a sequence squeezed between two sequences converging to the same limit converges to that limit. Written following along Alex Kontorovich's IAS lecture on Lean, working from the mathematical argument in the talk rather than from a solution file.

## Coursework

`Coursework/Sheet6.lean`

Completed exercises from Section 2 (real analysis) of Bhavik Mehta and Kevin Buzzard's Formalising Mathematics course (copyright Bhavik Mehta and Kevin Buzzard, Apache 2.0; the file header is preserved and this copy retains their license terms). These are course exercises with published solutions, included here as coursework rather than as independent results. The file will not compile standalone since it imports earlier sheets from the course repository; it is included for reading.

The limits proved here (sums, products via a square-root-of-epsilon split, uniqueness of limits) were also where I did most of my early tactic learning: `by_cases`, `specialize`, `choose`, `calc` blocks, and the discipline of isolating algebraic steps into `have ... := by ring` so that rewriting stays predictable.

## A note on AI-assisted development

I use AI assistants while learning Lean, and part of the value of a formal proof background is knowing when they are wrong. One concrete example from this repository: while proving `tendsTo_zero_mul_tendsTo_zero` in Sheet6, an assistant repeatedly proposed variants of `mul_lt_mul` that required `|b n| > 0`, a hypothesis that is not available and not needed. The correct lemma for the actual hypotheses is `mul_lt_mul_of_le_of_lt_of_nonneg_of_pos`, which needs only nonnegativity on one side. The failure mode is easy to understand: Mathlib has a dense cluster of similarly named `mul_lt_mul` variants differing only in which inequalities are strict and which sides need positivity, and a language model pattern-matching on shape will reach for a plausible name and quietly invent the missing hypothesis. Catching that kind of error is exactly what the compiler plus a careful reader are for.

## Background

Before Lean I spent eight years in enterprise risk management (stochastic capital modeling, regulatory capital review) after a PhD and a teaching postdoc. My longer writeups of formalization decisions live in the individual files as comments.
