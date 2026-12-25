# Lower Bound `C_110a = S(7) >= 6` (Lean 4.36.0)

Lean 4.36.0 formalization proving that no five (or fewer) real affine hyperplanes strictly slice all 448 edges of the 7-dimensional hypercube `{-1, 1}^7`, improving on the prior unstarred lower bound for `teorth/optimizationproblems` constant `110a` (`https://teorth.github.io/optimizationproblems/constants/110a.html`). This is an independent Lean 4 formalization of the result proved by A. Röhrig (2026) (`6*`); no code or certificate data was copied from Röhrig's repository.

## Main Theorems

Defined in `Challenge.lean` (zero local imports, zero custom definitions, two `sorry` placeholders for Comparator) and proved in `Solution.lean` (`0` `sorry`, axioms `[propext, Classical.choice, Quot.sound]`):

- `Hypercube110a.hypercube7_slicing_ge_6`
- `Hypercube110a.hypercube7_slicing_sInf_ge_6`

## Structure

- `Hypercube110a/Defs.lean`: hypercube edge-slicing definitions, positive-weight oriented representation, and bitwise monotonicity/comparison lemmas.
- `Hypercube110a/FaceAndRules.lean`: face-restriction induction reducing a `k`-face to sign bounds on layers `<= n - k` and `>= k`.
- `Hypercube110a/Checker.lean`: flat `Nat`-packed stack refutation checker (`BOOM`, `INC`, `CMP`, `SPLIT`) and soundness theorem, with zero custom `inductive` types.
- `Hypercube110a/Symmetry.lean`: hyperoctahedral symmetry invariance (`rowPerm`, `base`, `colPerm`, `cf`) and backward-induction prefix exclusion.
- `Hypercube110a/CertSmall.lean`, `Cert5.lean`: kernel-checked certificates for `(2, 1, 1)`, `(3, 2, 2)`, `(4, 3, 3)`, and `(5, 4, 4)`.
- `Hypercube110a/Cert7Levels.lean`, `Cert7Refute0..5.lean`, `Cert7TransA.lean`, `Cert7Trans5.lean`, `Cert7Trans6a.lean`, `Cert7Trans6b.lean`: chunked kernel-checked certificates covering all 228 canonical 5-plane orientation classes and 2,704 symmetry transitions for `(7, 5, 5)`.
- `Hypercube110a.lean`: assembly of `not_coversCube_7_5`.

## Build

```sh
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

## License

MIT License. Copyright (c) 2026 G. Du. See [`../LICENSE`](../LICENSE).
