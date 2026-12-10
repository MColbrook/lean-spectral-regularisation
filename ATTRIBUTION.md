# Sources and reused proofs

Matthew J. Colbrook is the author of the manuscript and of this submission. He checked the Lean statement in [Challenge.lean](Challenge.lean) against Theorem 1.1 of his manuscript, *Deterministic regularisation of the nonsymmetric eigenproblem*. The [submission metadata](formalization.yaml) identifies the reviewed manuscript by its SHA-256 digest and describes the AI agents’ work on the translation, proofs and checks.

## Mathlib

The proof uses the mathlib contributors' matrix algebra, norm, polynomial, order and complex-analysis libraries. Examples include Hans Parshall's matrix operator-norm development, Kenny Lau's polynomial separability results, and the finite-infimum results of Sébastien Gouëzel used to show that a pair of eigenvalues attains the gap. Mathlib's proof-producing arithmetic tactics also supply exact numerical certificates. The Apache-2.0 dependency and its revision are fixed by the Lake manifest. [Pinned mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) · [Manifest](lake-manifest.json)

## Ray

The inverse-branch argument uses Geoffrey Irving and the Ray contributors' formalisation of the Koebe quarter theorem, `koebe_quarter'`. Its 55 local Ray source files are unmodified. The source map identifies their exact revision and SHA-256 digests. [Koebe theorem](vendor/ray/Ray/Koebe/Koebe.lean) · [Source map](vendor/ray/pin.json) · [Licence](vendor/ray/LICENSE)

## Fast matrix multiplication

The proof of the arithmetic cost bound uses exact matrix multiplication rank estimates from Thomas Dybdahl Ahle's library. These build on OpenAI's original complex-field proof, selanavot's extension to arbitrary fields, and harfe's fixed-point formalisation. The 113 Lean files in this repository retain their upstream notices. The source map gives their local hashes and the exact upstream revisions. [Provenance](vendor/fast-matrix/UPSTREAM.md) · [Local port](vendor/fast-matrix/PORTING.md) · [Source map](vendor/fast-matrix/pin.json) · [Upstream citation](vendor/fast-matrix/CITATION-Ahle.cff)
