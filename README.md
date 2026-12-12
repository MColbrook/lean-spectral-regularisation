# Deterministic spectral regularisation of nonsymmetric matrices in cubic polylogarithmic time

**Matthew J. Colbrook**

This Lean 4 project formalises Theorem 1.1 of *Deterministic regularisation of the nonsymmetric eigenproblem* ([arXiv:2611.28614v2](https://arxiv.org/abs/2611.28614v2)). One deterministic exact-arithmetic program perturbs a complex matrix by a prescribed amount and returns an exact eigensystem of the perturbed matrix. It controls both the separation of the eigenvalues and the conditioning of an eigenbasis. The input may be defective.

## The theorem

Let $n \ge 2$, let $A \in \mathbb C^{n\times n}$ have Euclidean operator norm at most one, and let $0<\delta<1/2$. The program halts and returns $E$, a vector $\lambda$ of $n$ distinct eigenvalues, an eigenbasis $X$, and its inverse $W$. For $B=A+E$, its outputs satisfy

$$
\lVert E\rVert<\delta,\qquad XW=WX=I,\qquad B=X\operatorname{diag}(\lambda)W.
$$

The minimum gap between distinct eigenvalues of $B$ is positive, and

$$
\frac{\kappa_V(B)}{\operatorname{gap}(B)}
\le C\left(\frac n\delta\right)^{20/3}.
$$

Here $\kappa_V(B)$ is the infimum of $\lVert V\rVert\,\lVert V^{-1}\rVert$ over all diagonalising eigenbases of $B$. Every guarantee concerns the output decoded from the same halted execution. The program and positive constants $C,K$ are uniform in $n,A,\delta$. The public statement quantifies over a natural exponent $d$. The proof takes $d=12$ and bounds the number $t$ of executed instructions by $K n^3 (\log(n/\delta))^{12}$, where $\log$ is the natural logarithm.

## Reading the proof

Use `import Solution` to access the public theorem in another Lean file.

| File | What to look for |
| --- | --- |
| [Challenge.lean](Challenge.lean) | The independently specified theorem, including the machine, input and output layouts, norm, spectral gap and eigenbasis condition number. The single intentional `sorry` marks the target for Comparator. |
| [Solution.lean](Solution.lean) | The proved declaration `DeterministicSpectralRegularisation.theorem_1_1`. Its imports are independent of the Challenge. |
| [MachineFoundation.lean](SpectralRegularisation/MachineFoundation.lean) | The spectral definitions, the proof that a pair of eigenvalues attains the gap, and exact rational estimates used in the analysis. |
| [RootTheoremOneOneCompleteWork.lean](SpectralRegularisation/Implementation/RootTheoremOneOneCompleteWork.lean) | The final composition. It supplies the rank-update routines and their costs to the theorem that assembles the full program. |
| [RootAssemblyFullChallengeWithSelectedRowsWork.lean](SpectralRegularisation/Implementation/RootAssemblyFullChallengeWithSelectedRowsWork.lean) | The construction that chooses the program, establishes the uniform bounds and supplies the exponent 12. |
| [Scalar accounting](RootTheoremOneOnePaperOperationCostWork.lean) and [index semantics](RootPaperIndexInstructionSemanticsWork.lean) | The proof that at most $2t$ field operations and comparisons suffice on the same execution, including the zero test for division and the comparison for truncated index subtraction. |

The proof uses rank-one perturbations to separate the spectrum. A bound on the discriminant guides the choice of perturbations, and a quadratic penalty controls the accumulated displacement. Several updates share a reference eigenbasis. The formal machine uses exact real arithmetic, fixed rational literals and random-access memory. The complexity theorem concerns unit-cost field operations and comparisons, including on arbitrarily long integers. Bit complexity and floating-point stability are outside its scope. The formal implementation proves a cubic bound for the adaptive shift routine. The manuscript also gives a sharper sorting-based bound for that individual routine.

## Building and checking

Use the Lean version in [lean-toolchain](lean-toolchain) and the nine dependency revisions in [lake-manifest.json](lake-manifest.json). From the repository root, with the pinned dependencies available, run

```sh
lake build
lake env lean verification/Axioms.lean
```

The axiom query covers the main theorem and the scalar-accounting results. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The verification notes give the Comparator configuration, checker commands, observed output and the scope of the independent AI reviews. [Verification](verification/README.md) · [Machine-readable checks](verification/checks.json)

The project is licensed under Apache-2.0. The mathematical source, material AI contributions and review status are recorded in the submission metadata. The third-party credits identify the reused proofs and their licences. [Metadata](formalization.yaml) · [Attribution](ATTRIBUTION.md) · [Licence](LICENSE)
