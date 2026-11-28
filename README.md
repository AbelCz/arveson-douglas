# Arveson–Douglas conjecture for scalar homogeneous quotients

**Ábel Czupor · November 28, 2026 · Preprint, independent specialist review invited**

This repository accompanies a Lean-checked proof candidate for the full scalar homogeneous dimension-dependent conjecture. For every proper homogeneous ideal in the complex polynomial ring, including nonradical ideals, and every real exponent strictly larger than the complex dimension of its zero variety, all compressed-coordinate commutators in the Drury–Arveson quotient have summable powers of singular values.

[Manuscript (PDF)](paper/arveson-douglas-proof.pdf) · [TeX source](paper/arveson-douglas-proof.tex) · [ProofAtlas v28, #470](https://www.proofatlas.ai/data/open-problems/top500-v28.json)

The argument uses uniform polynomial division in two Gaussian variables, which bounds the projected derivative and each commutator block. A finite-module normalization bounds the cumulative quotient ranks. Dyadic summation then gives the asserted Schatten regularity.

## Reproduce

Install Elan and use the included Lean 4.19.0 pin. The Lake manifest pins the Mathlib dependency, including revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

```sh
lake exe cache get
lake build AD470.ExactOperators
lake env lean --trust=0 -DwarningAsError=true AD470/FinalEndpoint.lean
lake env lean --trust=0 -DwarningAsError=true AD470/ExactOperators.lean
```

- `AD470.DAGrade.homogeneous_quotient_schatten`: compactness and p-summable singular values in the graded quotient.
- `AD470.DAGrade.exactQuotientIso`: the unitary from the graded quotient to the orthogonal complement of the original closed ideal.
- `AD470.DAGrade.exact_compressed_coordinate_conjugacy`: the compressed coordinate operators under that identification.
- `AD470.DAGrade.ambient_shift_homogeneous_polynomial`: the ambient shift is coordinate multiplication on homogeneous polynomials.

Local fresh source replay passed. The principal declaration audits list only `propext`, `Classical.choice`, and `Quot.sound`. No claim is made for higher multiplicity, nonhomogeneous ideals, or strong Schatten membership at the critical exponent.

Original context: [Engliš–Eschmeier, pp. 1–2](https://users.math.cas.cz/~englis/85.pdf), and [Arici–Ge–Gerontogiannis, Conjecture 2.3](https://arxiv.org/html/2610.09836v1#S2.SS3). Developed with OpenAI Codex and ChatGPT assistance.
