# Hypercube Edge-Slicing Lower Bound `C_110a = S(7) >= 6`

Lean 4.36.0 proof of the lower bound `6 <= S(7)` for the minimum number of real affine hyperplanes slicing all 448 edges of `{-1, 1}^7`, corresponding to constant `110a` in `teorth/optimizationproblems` (`https://teorth.github.io/optimizationproblems/constants/110a.html`). This is an independent Lean 4 formalization of the result proved by A. Röhrig (2026) (`6*`); no code or certificate data was copied from Röhrig's repository.

The Lean package is located in [`lower-bound-lean/`](lower-bound-lean/).

## Build

```sh
cd lower-bound-lean
lake exe cache get
lake build
```

## References

- P. E. O'Neil, *Hyperplane cuts of an n-cube*, Discrete Mathematics 1(2) (1971), 193–195, `doi:10.1016/0012-365x(71)90025-2`.
- M. R. Emamy-Khansary and M. Ziegler, *New Bounds for Hypercube Slicing Numbers*, DMTCS Proceedings AA (2001), 155–164, `doi:10.46298/dmtcs.2296`.
- M. R. Emamy-K and M. Ziegler, *On the coverings of the d-cube for d <= 6*, Discrete Applied Mathematics 156 (2008), 3156–3165, `doi:10.1016/j.dam.2008.05.023`.
- D. Soiffer et al., *Improved Upper Bounds for Slicing the Hypercube*, `https://arxiv.org/abs/2602.16807` (2026).
- A. Röhrig, *Six hyperplanes are necessary and sufficient to slice the seven-dimensional cube*, `https://github.com/AndreRoehrig/optimization-constants-certificates/tree/18baa7c843a60162988fe09e3715afe7cad65d5f/hypercube-slicing` (2026).

## AI Assistance

Prepared with AI assistance.

## License

MIT License. Copyright (c) 2026 G. Du.
