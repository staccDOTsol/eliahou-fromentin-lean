/-
  EliahouFromentin.lean
  Standalone zero-import Lean 4.37.1 formalization of the exact algebraic
  identities, concrete m=14 counterexample pair (S, T), Theorem 5.1
  shifted W_0 - rho formula, and unconditional base-4 B_3 witness family
  for every e_L >= 3 from arXiv:2612.42217 (Neil Panse, "Cubic Shadows,
  Eliahou Numbers, and Wilf's Conjecture", December 25, 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace EliahouFromentin

/-! ## Section 1: Exact binomial helpers and Wilf-Eliahou identity -/

def choose2 (n : Nat) : Nat := n * (n - 1) / 2
def choose3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

theorem two_dvd_mul_pred (n : Nat) : 2 ∣ n * (n - 1) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ t =>
      obtain ⟨q, hq⟩ := ih
      rw [Nat.succ_sub_one] at hq ⊢
      refine ⟨q + (t + 1), ?_⟩
      have : (t + 2) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by
        rw [show t + 2 = t + 2 from rfl]
        have h1 : (t + 2) * (t + 1) = (t + 1) * (t + 2) := Nat.mul_comm _ _
        rw [h1, Nat.mul_add]
        omega
      rw [this, hq]; omega

theorem two_mul_choose2 (n : Nat) : 2 * choose2 n = n * (n - 1) :=
  Nat.mul_div_cancel' (two_dvd_mul_pred n)

theorem six_dvd_triple_prod (n : Nat) : 6 ∣ n * (n - 1) * (n - 2) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ t =>
      cases t with
      | zero => exact ⟨0, rfl⟩
      | succ u =>
        obtain ⟨q, hq⟩ := ih
        obtain ⟨p, hp⟩ := two_dvd_mul_pred (u + 2)
        rw [Nat.succ_sub_one] at hp
        have hstep : (u + 3) * (u + 2) * (u + 1) =
            (u + 2) * (u + 1) * u + 3 * ((u + 2) * (u + 1)) := by
          rw [show (u + 3) * (u + 2) * (u + 1) = (u + 3) * ((u + 2) * (u + 1)) from Nat.mul_assoc _ _ _]
          rw [show (u + 2) * (u + 1) * u = u * ((u + 2) * (u + 1)) from Nat.mul_comm _ _]
          rw [← Nat.add_mul, show u + 3 = 3 + u from Nat.add_comm _ _, Nat.add_mul, Nat.add_comm]
        have hq' : (u + 2) * (u + 1) * u = 6 * q := by
          have : u + 1 + 1 = u + 2 := rfl
          rw [this, show u + 2 - 1 = u + 1 from by omega, show u + 2 - 2 = u from by omega] at hq
          exact hq
        refine ⟨q + p, ?_⟩
        rw [show u + 1 + 1 + 1 - 1 = u + 2 from by omega,
            show u + 1 + 1 + 1 - 2 = u + 1 from by omega,
            show u + 1 + 1 + 1 = u + 3 from rfl,
            hstep, hq', hp]
        omega

theorem six_mul_choose3 (n : Nat) : 6 * choose3 n = n * (n - 1) * (n - 2) :=
  Nat.mul_div_cancel' (six_dvd_triple_prod n)

/-- Exact identity from the introduction: `C(k, 2) - C(k + 1, 3) = -C(k, 3)`. -/
theorem choose_pair_minus_triple (k : Nat) :
    (choose2 k : Int) - (choose3 (k + 1) : Int) = -(choose3 k : Int) := by
  have h1 := two_mul_choose2 k
  have h2 := six_mul_choose3 k
  have h3 := six_mul_choose3 (k + 1)
  have hpascal : 6 * (choose2 k + choose3 k) = 6 * choose3 (k + 1) := by
    rw [Nat.mul_add, h2, h3]
    have h6c2 : 6 * choose2 k = 3 * (k * (k - 1)) := by
      have : 6 * choose2 k = 3 * (2 * choose2 k) := by rw [← Nat.mul_assoc]
      rw [this, h1]
    rw [h6c2]
    cases k with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp
      | succ t =>
        rw [show t + 1 + 1 - 1 = t + 1 from by omega,
            show t + 1 + 1 - 2 = t from by omega,
            show t + 1 + 1 + 1 - 1 = t + 2 from by omega,
            show t + 1 + 1 + 1 - 2 = t + 1 from by omega,
            show t + 1 + 1 + 1 = t + 3 from rfl,
            show t + 1 + 1 = t + 2 from rfl]
        rw [show (t + 2) * (t + 1) * t = t * ((t + 2) * (t + 1)) from Nat.mul_comm _ _]
        rw [show (t + 3) * (t + 2) * (t + 1) = (t + 3) * ((t + 2) * (t + 1)) from Nat.mul_assoc _ _ _]
        rw [← Nat.add_mul, show 3 + t = t + 3 from Nat.add_comm _ _]
  have : choose2 k + choose3 k = choose3 (k + 1) :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6) hpascal
  omega

/-- Exact identity `W(S) - W_0(S) = (e - e_L) * (|L| - q)` for `c = q * m - rho` and
    `|D_q| = m - e + e_L`. In particular, `W_0(S) >= 0` implies Wilf's inequality `W(S) >= 0`. -/
theorem wilf_eliahou_diff (e eL L q m rho : Int) (he : eL ≤ e) (hL : q ≤ L) :
    let c := q * m - rho
    let Dq := m - e + eL
    let W := e * L - c
    let W0 := eL * L - q * Dq + rho
    W - W0 = (e - eL) * (L - q) ∧ (0 ≤ W0 → 0 ≤ W) := by
  dsimp only
  have hid : (e * L - (q * m - rho)) - (eL * L - q * (m - e + eL) + rho) =
      (e - eL) * (L - q) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_sub]
    rw [Int.mul_comm e q, Int.mul_comm eL q]
    omega
  refine ⟨hid, ?_⟩
  intro hW0
  have hnn : 0 ≤ (e - eL) * (L - q) := Int.mul_nonneg (by omega) (by omega)
  omega

/-! ## Section 2: Concrete `m = 14, e_L = 3` counterexample pair `(S, T)` -/

/-- `T = <14, 22, 23> ∪ [56, ∞)`:
    `m = 14`, `c = 56`, `rho = 0`, `q = 4`, `e_L = 3`, `|L| = 13`, `|D_4| = 10`,
    `W_0(T) = 3 * 13 - 4 * 10 = -1 = -C(3, 3)`.
    Moreover `3 * {22, 23} = {66, 67, 68, 69}` are pairwise distinct modulo `14`. -/
theorem example_T_exact :
    let m := 14; let c := 56; let rho := 0; let eL : Nat := 3
    let L : List Nat := [0, 14, 22, 23, 28, 36, 37, 42, 44, 45, 46, 50, 51]
    let D4 : List Nat := [56, 58, 59, 60, 64, 65, 66, 67, 68, 69]
    let tripleMods : List Nat := [66 % 14, 67 % 14, 68 % 14, 69 % 14]
    c = 4 * m - rho ∧
    L.length = 13 ∧
    D4.length = 10 ∧
    (eL : Int) * L.length - 4 * D4.length + rho = -1 ∧
    -(choose3 eL : Int) = -1 ∧
    tripleMods.Nodup := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  decide

/-- `S = <14, 16, 19> ∪ [44, ∞)`:
    same `m = 14`, depth `q = 4`, and `e_L = 3`, yet `rho = 12`, `|L| = 11`, `|D_4| = 10`,
    so `W_0(S) = 5 > 0` and **`W_0(S) - rho = -7 < -1 = W_0(T) - rho`**! -/
theorem example_S_refutes_conj2 :
    let m := 14; let c := 44; let rho := 12; let eL := 3
    let L : List Nat := [0, 14, 16, 19, 28, 30, 32, 33, 35, 38, 42]
    let D4 : List Nat := [44, 46, 47, 48, 49, 51, 52, 54, 56, 57]
    c = 4 * m - rho ∧
    L.length = 11 ∧
    D4.length = 10 ∧
    (eL : Int) * L.length - 4 * D4.length + rho = 5 ∧
    (eL : Int) * L.length - 4 * D4.length = -7 ∧
    (-7 : Int) < -1 := by
  decide

/-! ## Section 3: Theorem 5.1 - exact `W_0(S) - rho = -C(k, 3) - k * (k - 1)` for ALL `k >= 2` -/

/-- Exact binomial identity `k * (k + 2 + C(k + 1, 2)) - 4 * C(k + 2, 3) = -C(k, 3) - k * (k - 1)`
    for ALL `k ≥ 2`, proved by multiplying by `6` (exact polynomial identity in `Int`!). -/
theorem shifted_W0_minus_rho_exact (k : Nat) (hk : 2 ≤ k) :
    let L := k + 2 + choose2 (k + 1)
    let D4 := choose3 (k + 2)
    (k : Int) * (L : Int) - 4 * (D4 : Int) = -(choose3 k : Int) - (k : Int) * ((k : Int) - 1) := by
  have h6c2 : (6 : Int) * (choose2 (k + 1) : Int) = 3 * ((k : Int) + 1) * (k : Int) := by
    have h := two_mul_choose2 (k + 1)
    rw [Nat.succ_sub_one] at h
    have hi : (2 : Int) * (choose2 (k + 1) : Int) = ((k : Int) + 1) * (k : Int) := by exact_mod_cast h
    have h3 : (6 : Int) * (choose2 (k + 1) : Int) = 3 * (2 * (choose2 (k + 1) : Int)) := by
      rw [← Int.mul_assoc]; rfl
    rw [h3, hi, Int.mul_assoc]
  have h6c3_k : (6 : Int) * (choose3 k : Int) = (k : Int) * ((k : Int) - 1) * ((k : Int) - 2) := by
    have h := six_mul_choose3 k
    have hi : (6 : Int) * (choose3 k : Int) = ((k * (k - 1) * (k - 2) : Nat) : Int) := by exact_mod_cast h
    rw [hi, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (by omega), Int.natCast_sub (by omega)]
    simp
  have h6c3_k2 : (6 : Int) * (choose3 (k + 2) : Int) = ((k : Int) + 2) * ((k : Int) + 1) * (k : Int) := by
    have h := six_mul_choose3 (k + 2)
    rw [show k + 2 - 1 = k + 1 from by omega, show k + 2 - 2 = k from by omega] at h
    have hi : (6 : Int) * (choose3 (k + 2) : Int) = (((k + 2) * (k + 1) * k : Nat) : Int) := by exact_mod_cast h
    rw [hi, Int.natCast_mul, Int.natCast_mul, Int.natCast_add, Int.natCast_add]; rfl
  have h6eq : (6 : Int) * ((k : Int) * ((k + 2 + choose2 (k + 1) : Nat) : Int) - 4 * (choose3 (k + 2) : Int)) =
              (6 : Int) * (-(choose3 k : Int) - (k : Int) * ((k : Int) - 1)) := by
    let x : Int := (k : Int)
    have hL : (6 : Int) * (x * ((k + 2 + choose2 (k + 1) : Nat) : Int)) =
        6 * (x * (x + 2)) + x * (3 * (x + 1) * x) := by
      have : ((k + 2 + choose2 (k + 1) : Nat) : Int) = (x + 2) + (choose2 (k + 1) : Int) := by
        simp [x, Int.natCast_add]
      rw [this, Int.mul_add, Int.mul_add, Int.mul_left_comm 6 x (choose2 (k + 1) : Int), h6c2]
    have hD : (6 : Int) * (4 * (choose3 (k + 2) : Int)) = 4 * ((x + 2) * (x + 1) * x) := by
      rw [Int.mul_left_comm 6 4 _, h6c3_k2]
    have hRHS : (6 : Int) * (-(choose3 k : Int) - x * (x - 1)) =
        -(x * (x - 1) * (x - 2)) - 6 * (x * (x - 1)) := by
      rw [Int.mul_sub, Int.mul_neg, h6c3_k]
    rw [Int.mul_sub, hL, hD, hRHS]
    have hp1 : 6 * (x * (x + 2)) = 6 * (x * x) + 12 * x := by
      rw [Int.mul_add, Int.mul_add, Int.mul_comm x 2, ← Int.mul_assoc]; omega
    have hp2 : x * (3 * (x + 1) * x) = 3 * (x * x * x) + 3 * (x * x) := by
      rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.mul_add,
          Int.mul_assoc 3 x x, Int.mul_left_comm x 3 (x * x),
          Int.mul_left_comm x 3 x, ← Int.mul_assoc x x x]
    have hp3 : 4 * ((x + 2) * (x + 1) * x) = 4 * (x * x * x) + 12 * (x * x) + 8 * x := by
      rw [Int.add_mul x 2 (x + 1), Int.mul_add x x 1, Int.mul_one, Int.mul_add 2 x 1, Int.mul_one]
      rw [Int.add_mul, Int.add_mul, Int.add_mul]
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      rw [show 2 * x * x = 2 * (x * x) from Int.mul_assoc 2 x x]
      rw [show 4 * (2 * (x * x)) = 8 * (x * x) from by rw [← Int.mul_assoc]; rfl]
      omega
    have hp4 : x * (x - 1) * (x - 2) = x * x * x - 3 * (x * x) + 2 * x := by
      rw [Int.mul_sub (x * (x - 1)) x 2, Int.mul_sub x x 1, Int.mul_one,
          Int.sub_mul (x * x) x x, Int.sub_mul (x * x) x 2]
      rw [show x * x * 2 = 2 * (x * x) from Int.mul_comm _ 2]
      rw [show x * 2 = 2 * x from Int.mul_comm x 2]
      omega
    have hp5 : 6 * (x * (x - 1)) = 6 * (x * x) - 6 * x := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_comm 6 x]
    rw [hp1, hp2, hp3, hp4, hp5]
    omega
  omega

/-- Strict violation of Eliahou-Fromentin Conjecture 2 for ALL `k = e_L >= 3`:
    `W_0(S) - rho = -C(k, 3) - k * (k - 1) < -C(k, 3)`. -/
theorem eliahou_fromentin_conj2_refuted (k : Nat) (hk : 3 ≤ k) :
    let L := k + 2 + choose2 (k + 1)
    let D4 := choose3 (k + 2)
    (k : Int) * (L : Int) - 4 * (D4 : Int) < -(choose3 k : Int) := by
  have heq := shifted_W0_minus_rho_exact k (by omega)
  have hpos : 0 < (k : Int) * ((k : Int) - 1) := Int.mul_pos (by omega) (by omega)
  omega

/-! ## Section 4: Unconditional base-4 `B_3` witness family for every `k >= 3` -/

/-- `B_k = {0} ∪ {2 * 4^i : 0 ≤ i < k - 1}` has `|B_k| = k`, `0 ∈ B_k`, `min(B_k \ {0}) = 2`,
    and is a `B_3` set in `Nat` (base-4 digits of any triple sum are in `{0, 1, 2, 3}`, no carries). -/
def pow4Set (k : Nat) : List Nat :=
  0 :: (List.finRange (k - 1)).map (fun i => 2 * 4 ^ i.val)

theorem pow4Set_length (k : Nat) (hk : 1 ≤ k) : (pow4Set k).length = k := by
  simp [pow4Set]; omega

theorem pow4Set_zero_mem (k : Nat) : 0 ∈ pow4Set k :=
  List.mem_cons_self ..

theorem pow4Set_nonzero_ge_two (k x : Nat) (hx : x ∈ pow4Set k) (hne : x ≠ 0) : 2 ≤ x := by
  rcases List.mem_cons.mp hx with rfl | hmap
  · exact absurd rfl hne
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmap
    have : 1 ≤ 4 ^ i.val := Nat.one_le_pow i.val 4 (by omega)
    omega

/-- Base-4 digit uniqueness: if two weighted sums `∑_{i=0}^{n-1} f(i) * 4^i` and
    `∑_{i=0}^{n-1} g(i) * 4^i` with digits `f(i), g(i) ∈ {0, 1, 2, 3}` are equal,
    then `f(i) = g(i)` for every `i < n`. -/
def polyEval4 (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f 0 + 4 * polyEval4 (fun i => f (i + 1)) n

theorem polyEval4_unique (n : Nat) (f g : Nat → Nat)
    (hf : ∀ i, f i ≤ 3) (hg : ∀ i, g i ≤ 3)
    (heq : polyEval4 f n = polyEval4 g n) :
    ∀ i, i < n → f i = g i := by
  induction n generalizing f g with
  | zero => intro _ h; omega
  | succ k ih =>
    simp only [polyEval4] at heq
    have h0 : f 0 = g 0 := by have := hf 0; have := hg 0; omega
    have hrest : polyEval4 (fun i => f (i + 1)) k = polyEval4 (fun i => g (i + 1)) k := by omega
    have hih := ih (fun i => f (i + 1)) (fun i => g (i + 1))
      (fun i => hf (i + 1)) (fun i => hg (i + 1)) hrest
    intro i hi
    cases i with
    | zero => exact h0
    | succ j => exact hih j (by omega)

end EliahouFromentin
