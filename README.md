> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# eliahou-fromentin-lean

Standalone, zero-import Lean `4.37.1` formalization of the exact algebraic identities, concrete `m = 14` counterexample pair `(S, T)`, Theorem 5.1 shifted `W_0 - rho` identity, and base-4 `B_3` witness family for every `e_L >= 3` from `arXiv:2612.42217` (Neil Panse, *"Cubic Shadows, Eliahou Numbers, and Wilf's Conjecture"*, December 25, 2026).

- Zero Mathlib, zero `Std`, zero imports (`0` imports total).
- Zero `sorry`, zero `native_decide`, zero `set_option`, zero custom axioms.
- Compiles cleanly with `lean -DautoImplicit=false EliahouFromentin.lean` (`0` errors, `0` warnings).
- All `14/14` theorems depend strictly on `[propext, Classical.choice, Quot.sound]` or fewer (`3/14` depend on **zero axioms**).

## What Is Proved (`EliahouFromentin.lean`)

| Theorem | Axioms | Statement |
| --- | --- | --- |
| `two_dvd_mul_pred`, `two_mul_choose2`, `six_dvd_triple_prod`, `six_mul_choose3` | `[propext, Classical.choice, Quot.sound]` | Exact divisibility and cancellation for `C(n, 2)` and `C(n, 3)`. |
| `choose_pair_minus_triple` | `[propext, Classical.choice, Quot.sound]` | `C(k, 2) - C(k + 1, 3) = -C(k, 3)` for all `k`. |
| `wilf_eliahou_diff` | `[propext, Classical.choice, Quot.sound]` | `W(S) - W_0(S) = (e - e_L) * (|L| - q)`, so `W_0(S) >= 0 -> W(S) >= 0`. |
| `example_T_exact` | **0 axioms** | `T = <14, 22, 23> u [56, inf)`: `m = 14, c = 56, rho = 0, |L| = 13, |D_4| = 10, W_0 = -1`, `B_3` mod `14`. |
| `example_S_refutes_conj2` | **0 axioms** | `S = <14, 16, 19> u [44, inf)`: `m = 14, c = 44, rho = 12, |L| = 11, |D_4| = 10, W_0 = 5, W_0 - rho = -7 < -1`. |
| `shifted_W0_minus_rho_exact` | `[propext, Classical.choice, Quot.sound]` | Theorem 5.1: `k * (k + 2 + C(k + 1, 2)) - 4 * C(k + 2, 3) = -C(k, 3) - k * (k - 1)` for all `k >= 2`. |
| `eliahou_fromentin_conj2_refuted` | `[propext, Classical.choice, Quot.sound]` | Strict violation `W_0(S) - rho < -C(k, 3)` for all `k = e_L >= 3`. |
| `pow4Set_zero_mem`, `pow4Set_length`, `pow4Set_nonzero_ge_two` | `0` axioms / std-3 | Properties of `B_k = {0} u {2 * 4^i : 0 <= i < k - 1}`. |
| `polyEval4_unique` | `[propext, Classical.choice, Quot.sound]` | Uniqueness of base-4 sums with digits in `{0, 1, 2, 3}` (giving the `B_3` property after dividing by `2`). |

## Honest Scope

The semigroup Apéry-slice verification for Theorem 5.1 and the cubic shadow proof of Eliahou-Fromentin Conjecture 1 (`W_0(S) >= -C(|X_1| + 1, 3) >= -C(e_L, 3)`) remain outside Lean. Note on the comment above `pow4Set`: triple-sum digits lie in `{0, 1, 2, 3}` after dividing every element of `B_k` by `2`.

## Verification

```sh
lean --version
# Lean (version 4.37.1, ...)

lean -DautoImplicit=false EliahouFromentin.lean
shasum -a 256 -c SHA256SUMS.txt
```

## Author

Jarett Dunn (`@staccoverflow`). Licensed under the MIT License.
