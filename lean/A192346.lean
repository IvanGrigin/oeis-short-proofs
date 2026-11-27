import Mathlib

/-!
# OEIS A192346: Barker's recurrence and generating function

Definition as in the entry (Clark Kimberling): `p(n, x) = ((x + d)^n + (x − d)^n)/2` with
`d = √(x + 2)`; reduce `p(n, x)` by `x² → x + 1` to `c(n) + b(n)·x`.  A192346(n) is the
constant coefficient of the reduction of `p(n−1, x)` (offset 1, `n ≥ 1`).

Here `p` is defined by its recurrence and `p_spec` proves the defining identity
`2·p(n, x) = (x + d)^n + (x − d)^n` in every commutative ring with `d² = x + 2`; the reduction
is `Polynomial.modByMonic` by `x² − x − 1` (`red`: it equals `c(n) + b(n)·x`).

Proved in full (Barker's conjectures, see `../../fav-5.2/PROOFS.md` §2):
* `rec`: `a(n) = 2a(n−1) + 6a(n−2) − 2a(n−3) − a(n−4)` for `n ≥ 5`;
* `gf`: `(1 − 2x − 6x² + 2x³ + x⁴) · Σ_{n≥1} a(n) xⁿ = −x(x + 1)(3x − 1)` as formal power
  series over `ℤ`, i.e. the g.f. is `−x(x + 1)(3x − 1)/(x⁴ + 2x³ − 6x² − 2x + 1)`.
* `first_terms`: the first terms against the entry.
-/

namespace A192346

open Polynomial

/-- `p(n, x)`, through the recurrence `p(n+2) = 2x·p(n+1) − (x² − x − 2)·p(n)`, `p(0) = 1`,
`p(1) = x`.  `p_spec` shows this is the OEIS polynomial `((x+d)^n + (x−d)^n)/2`, `d² = x+2`. -/
noncomputable def p : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | (n + 2) => 2 * X * p (n + 1) - (X ^ 2 - X - 2) * p n

/-- In any commutative ring, for `d² = x + 2`: `2·p(n, x) = (x + d)^n + (x − d)^n`. -/
theorem p_spec {S : Type*} [CommRing S] (x d : S) (hd : d ^ 2 = x + 2) (n : ℕ) :
    2 * aeval x (p n) = (x + d) ^ n + (x - d) ^ n := by
  have key : ∀ n, 2 * aeval x (p n) = (x + d) ^ n + (x - d) ^ n ∧
      2 * aeval x (p (n + 1)) = (x + d) ^ (n + 1) + (x - d) ^ (n + 1) := by
    intro n
    induction n with
    | zero => constructor <;> simp [p] <;> ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, p]
      simp only [map_sub, map_mul, map_ofNat, aeval_X, map_pow]
      linear_combination (2 * x) * ih.2 - (x ^ 2 - x - 2) * ih.1 -
        ((x + d) ^ n + (x - d) ^ n) * hd
  exact (key n).1

/-- The reduction modulus `x² − x − 1` (reduction by `x² → x + 1`). -/
noncomputable def q : ℤ[X] := X ^ 2 - X - 1

theorem q_monic : q.Monic := by unfold q; monicity!

theorem q_degree : q.degree = 2 := by unfold q; compute_degree!

/-- Coordinates `(c n, b n)` of the reduction `c(n) + b(n)·x`. -/
def r : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | (n + 2) => (2 * (r (n + 1)).2 + (r n).1, 2 * (r (n + 1)).2 + 2 * (r (n + 1)).1 + (r n).2)

def c (n : ℕ) : ℤ := (r n).1
def b (n : ℕ) : ℤ := (r n).2

theorem c_succ_succ (n : ℕ) : c (n + 2) = 2 * b (n + 1) + c n := rfl
theorem b_succ_succ (n : ℕ) : b (n + 2) = 2 * b (n + 1) + 2 * c (n + 1) + b n := rfl

theorem dvd_sub_red (n : ℕ) : q ∣ p n - (C (c n) + C (b n) * X) := by
  have key : ∀ n, q ∣ p n - (C (c n) + C (b n) * X) ∧
      q ∣ p (n + 1) - (C (c (n + 1)) + C (b (n + 1)) * X) := by
    intro n
    induction n with
    | zero => constructor <;> simp [p, c, b, r]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : p (n + 2) - (C (c (n + 2)) + C (b (n + 2)) * X) =
          2 * X * (p (n + 1) - (C (c (n + 1)) + C (b (n + 1)) * X)) -
            (X ^ 2 - X - 2) * (p n - (C (c n) + C (b n) * X)) +
            q * (2 * C (b (n + 1)) - (C (c n) + C (b n) * X)) := by
        rw [p, c_succ_succ, b_succ_succ]
        simp only [map_add, map_mul, map_ofNat, q]
        ring
      rw [show n + 1 + 1 = n + 2 from rfl, e]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right ih.2 _) (dvd_mul_of_dvd_right ih.1 _))
        (dvd_mul_right _ _)
  exact (key n).1

/-- The reduction of `p(n, x)` by `x² → x + 1` is `c(n) + b(n)·x`. -/
theorem red (n : ℕ) : p n %ₘ q = C (c n) + C (b n) * X := by
  rw [modByMonic_eq_of_dvd_sub q_monic (dvd_sub_red n), (modByMonic_eq_self_iff q_monic).mpr]
  rw [q_degree, add_comm]
  exact lt_of_le_of_lt degree_linear_le (by decide)

theorem red_coeff0 (n : ℕ) : (p n %ₘ q).coeff 0 = c n := by
  rw [red, coeff_add, coeff_C_mul_X, coeff_C]; simp
theorem red_coeff1 (n : ℕ) : (p n %ₘ q).coeff 1 = b n := by
  rw [red, coeff_add, coeff_C_mul_X, coeff_C]; simp

theorem c_rec (n : ℕ) : c (n + 4) = 2 * c (n + 3) + 6 * c (n + 2) - 2 * c (n + 1) - c n := by
  have h0 := c_succ_succ n
  have h1 := c_succ_succ (n + 1)
  have h2 := c_succ_succ (n + 2)
  have g1 := b_succ_succ (n + 1)
  linear_combination -h0 - 2 * h1 + h2 + 2 * g1

theorem b_rec (n : ℕ) : b (n + 4) = 2 * b (n + 3) + 6 * b (n + 2) - 2 * b (n + 1) - b n := by
  have h1 := c_succ_succ (n + 1)
  have g0 := b_succ_succ n
  have g2 := b_succ_succ (n + 2)
  linear_combination 2 * h1 - g0 + g2

/-- **A192346** (offset 1). -/
noncomputable def a (n : ℕ) : ℤ := (p (n - 1) %ₘ q).coeff 0

theorem a_eq (n : ℕ) : a (n + 1) = c n := by simp [a, red_coeff0]

/-- **Barker's recurrence.** -/
theorem rec (n : ℕ) (hn : 5 ≤ n) :
    a n = 2 * a (n - 1) + 6 * a (n - 2) - 2 * a (n - 3) - a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 3 + 1 by omega, show m + 5 - 2 = m + 2 + 1 by omega,
    show m + 5 - 3 = m + 1 + 1 by omega, show m + 5 - 4 = m + 1 by omega,
    show m + 5 = m + 4 + 1 by omega]
  simp only [a_eq]
  exact c_rec m

theorem first_terms : List.map (fun n => c n) (List.range 8) = [1, 0, 3, 4, 25, 68, 275, 904] := by decide

open PowerSeries in
/-- **Barker's generating function.** -/
theorem gf :
    (1 - 2 * PowerSeries.X - 6 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 :
        ℤ⟦X⟧) * PowerSeries.mk (fun n => if n = 0 then 0 else a n) = -PowerSeries.X * (PowerSeries.X + 1) * (3 * PowerSeries.X - 1) := by
  have hS : PowerSeries.mk (fun n => if n = 0 then 0 else a n) =
      PowerSeries.X * PowerSeries.mk c := by
    ext n
    rcases n with _ | n
    · simp
    · rw [coeff_succ_X_mul]; simp [a_eq]
  have hT : (1 - 2 * PowerSeries.X - 6 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
      PowerSeries.X ^ 4 : ℤ⟦X⟧) * PowerSeries.mk c = -(PowerSeries.X + 1) * (3 * PowerSeries.X - 1) := by
    rw [← sub_eq_zero]
    have h : (1 - 2 * PowerSeries.X - 6 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
        PowerSeries.X ^ 4 : ℤ⟦X⟧) * PowerSeries.mk c - (-(PowerSeries.X + 1) * (3 * PowerSeries.X - 1)) =
        PowerSeries.mk c - (2 : ℤ) • (PowerSeries.X ^ 1 * PowerSeries.mk c) -
          (6 : ℤ) • (PowerSeries.X ^ 2 * PowerSeries.mk c) +
          (2 : ℤ) • (PowerSeries.X ^ 3 * PowerSeries.mk c) +
          PowerSeries.X ^ 4 * PowerSeries.mk c - (PowerSeries.X ^ 0 - (2 : ℤ) • PowerSeries.X ^ 1 - (3 : ℤ) • PowerSeries.X ^ 2) := by
      simp only [zsmul_eq_mul]; push_cast; ring
    rw [h]
    ext n
    simp only [map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, map_zero, smul_eq_mul]
    match n with
    | 0 => simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X] <;> decide
    | 1 => simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X] <;> decide
    | 2 => simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X] <;> decide
    | 3 => simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X] <;> decide
    | m + 4 =>
      simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X]
      linear_combination c_rec m
  rw [hS, mul_left_comm, hT]
  ring

end A192346

#print axioms A192346.rec
#print axioms A192346.gf
#print axioms A192346.p_spec
#print axioms A192346.red
