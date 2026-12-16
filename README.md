# A105751: density-one form of Moll's conjecture for primes p ≡ 1 (mod 4)

Lean 4 formalization related to the Left to Solve problem
[OeisA105751.conjecture.variants.moll_p_mod_4_eq_1](https://lefttosolve.com/p/OeisA105751.conjecture.variants.moll_p_mod_4_eq_1)
(OEIS [A105751](https://oeis.org/A105751): a(n) = imaginary part of ∏_{k=0}^{n} (1 + k·i)).

## What is proved

Theorem `A105751Density.density_one` (`A105751Density/Main.lean`): for every prime p ≡ 1 (mod 4) and every ε > 0,
the set of n with |(p−1)·v_p(a(n))/n − 1| > ε has natural density 0.

This is the **density-one** form. It does **not** prove the official target, which asks for the limit for every n.
The official problem remains open; the open core is a uniform bound on the tie excess.

The proof is sorry-free. `#print axioms A105751Density.density_one` reports only
`propext`, `Classical.choice`, `Quot.sound`.

## Credits

The density-one result itself is not new: @siddsg7 proved it on the Left to Solve problem page, with a sharper
bound of O_{p,ε}(log² X) exceptions. What this repository adds is a complete machine-checked proof.

`A105751Density/LTS_H1.lean` and `A105751Density/LTS_H2.lean` are adapted from
[lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) (commit 302b6778),
including work of Sheikh Azizul Hakim in PR #2836 and reduction R1 by @ZenimXD. That repository is Apache-2.0.

## Build

```
lake exe cache get   # optional, fetches prebuilt Mathlib
lake build
```

Toolchain: see `lean-toolchain` (Lean v4.37.0-rc1, Mathlib v4.37.0-rc1).

## License

Apache License 2.0, see `LICENSE`.
