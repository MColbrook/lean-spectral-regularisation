# Verifying Theorem 1.1

The configured comparison selects a single public declaration, `DeterministicSpectralRegularisation.theorem_1_1`. Its target and the definitions needed to read it are in the Challenge. The Solution supplies the proof from its own imports. [Challenge](../Challenge.lean) · [Solution](../Solution.lean) · [Comparator configuration](../comparator.json)

## Reproduce the checks

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Lake resolves the dependency revisions from the committed manifest. On Linux, the stock Comparator also requires a working Bubblewrap installation. Run these commands from the repository root.

```sh
lean --version
lake build
lake env lean verification/Axioms.lean
lake comparator --config comparator.json
```

The default build includes the two modules for scalar accounting. For the registry comparison, the pinned Palomar runner invokes `lake build Solution` and compiles the Challenge separately against its trusted dependencies.

Palomar's [run on `21dc1b3`](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/48513857270) exhausted the 32 GiB runner's memory while building `Solution`. The [Lake configuration](../lakefile.lean) now builds the project modules imported by the theorem and scalar-accounting roots in dependency order, in batches of at most four, with one Lean worker thread per compiler process. Both `lake build Solution` and the default build use this schedule. External packages retain their own build settings.

The local release check recorded below reused previously verified objects for byte-identical sources and re-elaborated the edited files. The source and Lakefile hashes in [checks.json](checks.json) describe that release, before the build schedule changed.

The combined query prints the axioms of the public theorem and eight scalar-accounting results. For the main theorem the output is

```text
'DeterministicSpectralRegularisation.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For an example of a numerical certificate, see `parameter_arithmetic`. It uses exact rationals to prove $20/3-166479/25000=563/75000>0$. The kernel checks the resulting proof term. [Machine foundation](../SpectralRegularisation/MachineFoundation.lean) · [Axiom queries](Axioms.lean)

## Checker evidence

Stock Lean Comparator checked the protected Challenge and Solution exports. The checker ran with read-only inputs and the three configured axioms. The command below uses the file names inside its sandbox.

```sh
lake comparator --config /config.json --challenge-from-export /challenge.ndjson --solution-from-export /solution.ndjson
```

```text
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

The independent con-ron kernel checked the same Solution export. Its executable and input were mounted in its sandbox at `/checker` and `/input.export`.

```sh
/checker --jobs=24 --verified /input.export
```

```text
con-ron: accepted 161173 declarations (--verified)
```

Both processes exited with status 0. The Solution export was 3,239,708,868 bytes. On the verification machine, the stock comparison took 3 hours and 30 minutes and con-ron took 7 minutes and 21 seconds. NanoDa and con-leche also accepted that Solution export. The machine-readable record gives the export hashes, commands and outcomes and distinguishes the release checks from the kernel runs on the protected inputs. These are local checker results. Hosted submission and editorial review are separate steps. [Checker record](checks.json)

## Statement fidelity and review

Matthew J. Colbrook checked the translation of Theorem 1.1 by comparing the [Lean statement](../Challenge.lean) with the mathematical statement in his manuscript.

An AI reviewer compared the Challenge against Matthew J. Colbrook's manuscript. It checked the order of quantifiers, the complex domain and operator norm, both strict input bounds on $\delta$, all decoded outputs, and the spectral and running-time exponents. The public theorem quantifies over $d$ and the construction chooses $12$. The formal gap is an infimum over distinct characteristic roots. A separate lemma proves that a pair of eigenvalues attains it for the output spectrum.

Separate AI reviews examined the assembly of the full theorem and the presentation of the result. Some reviewers had contributed to imported proof components. The project claims no independent human review of the Lean proof. The checks cover Theorem 1.1 in the exact-arithmetic model, together with the separate bound of two scalar operations or comparisons per executed instruction. They do not establish bit complexity, floating-point stability, the manuscript's sharper local bound for adaptive shift selection, or the correctness of every intermediate argument as written. [Scope and automation disclosures](../formalization.yaml)

For this release, a further AI reviewer compared the Challenge against the fingerprinted manuscript and the independently reviewed statement. Its definitions and target agree with the reviewed version, and the selected Solution declaration retains the proof of that target. The reviewer also checked the README's account of the exponent, scalar accounting and scope. This reviewer wrote the release metadata and reviewed the Lean source and README written by others.

The offline PalomarSubmission checks used revision `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`. Its metadata loader accepted the YAML at submission commit `d2d62e0`, and its source scanner reported zero issues across 8,040 Lean files. The longest source is 8,840 lines. The check covered the repository licence, Comparator configuration and exclusion of compiled artefacts.
