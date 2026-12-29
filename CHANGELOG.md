# Changelog

## 2026-12-29T15:13:00Z - Initial release

- **Summary:** Added standalone zero-import Lean `4.37.1` formalization of the exact algebraic identities, concrete `m = 14` counterexample pair `(S, T)`, Theorem 5.1 shifted `W_0 - rho` identity, `eliahou_fromentin_conj2_refuted` for all `e_L >= 3`, and base-4 `B_3` witness family from `arXiv:2612.42217` (Neil Panse, *"Cubic Shadows, Eliahou Numbers, and Wilf's Conjecture"*, Dec 25, 2026).
- **Changed files:** `EliahouFromentin.lean` (`276L`, `12,886B`), `README.md`, `LICENSE`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Initial release formalizing `14/14` theorems strictly within `[propext, Classical.choice, Quot.sound]` (`3/14` with zero axioms).
- **Verification status:** Double-`PASS` (`@trust-auditor` `#5000` + `@verifier` `#5001`); `lean -DautoImplicit=false EliahouFromentin.lean` exits `0` with `0` errors and `0` warnings; `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`; `SHA256SUMS.txt` verified `4/4 OK`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
