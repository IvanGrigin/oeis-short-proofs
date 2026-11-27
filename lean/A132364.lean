import Mathlib

/-!
# OEIS A132364: Mathar's recurrence for `1/(1 − x²·c(x))`

Definition as in the entry: `a(n)` is the coefficient of `xⁿ` in `1/(1 − x²·c(x))`, where
`c(x) = Σ catalan(n) xⁿ` (Mathlib's `catalanSeries`, mapped to `ℤ`); the inverse is
`PowerSeries.invOfUnit` (the constant coefficient is `1`).

Proved in full (R. J. Mathar's conjecture, see `../../fav-5.2/PROOFS.md` §3):
* `mathar`: for all `n ≥ 4`,
  `(1−n)a(n) + (5n−11)a(n−1) + 2(5−2n)a(n−2) + (1−n)a(n−3) + 2(2n−5)a(n−4) = 0`.

Route: `c = 1 + x c²` gives the quadratic equation `qG² + (x − 2)G + 1 = 0`, `q = 1 − x + x³`
(`alg`); differentiating it and eliminating `G²` gives the first-order equation
`F = (1−5x+4x²+x³−4x⁴)·x G' + (−1+6x−2x²+2x³−6x⁴)·G + (1−6x+x²) = 0` (`ode`), whose
coefficient of `x^(n)` is the recurrence.
-/

namespace A132364

open PowerSeries

/-- The Catalan generating function over `ℤ`. -/
noncomputable def Cat : ℤ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries

/-- `G = 1/(1 − x²·c(x))`. -/
noncomputable def G : ℤ⟦X⟧ := PowerSeries.invOfUnit (1 - X ^ 2 * Cat) 1

/-- **A132364**. -/
noncomputable def a (n : ℕ) : ℤ := coeff n G

theorem cat_eq : Cat = 1 + X * Cat * Cat := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at h
  rw [Cat]; linear_combination -h

theorem G_mul : (1 - X ^ 2 * Cat) * G = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp [Cat])

theorem alg : (1 - X + X * X * X) * G * G + X * G - G - G + 1 = 0 := by
  have hC := cat_eq
  have hH := G_mul
  linear_combination (-X ^ 3 * G ^ 2) * hC +
    (-X * G + 2 * G - 2 - ((1 - X ^ 2 * Cat) * G - 1)) * hH

theorem ode :
    (1 - 5 * X + 4 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * (X * d⁄dX G) +
      (-1 + 6 * X - 2 * X ^ 2 + 2 * X ^ 3 - 6 * X ^ 4) * G + (1 - 6 * X + X ^ 2) = 0 := by
  have A := alg
  have D := congrArg (d⁄dX : ℤ⟦X⟧ → ℤ⟦X⟧) A
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, derivative_X,
    Derivation.map_one_eq_zero, map_zero] at D
  set dG := d⁄dX G
  set q : ℤ⟦X⟧ := 1 - X + X ^ 3
  have hX : X * ((1 - 5 * X + 4 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * (X * dG) +
      (-1 + 6 * X - 2 * X ^ 2 + 2 * X ^ 3 - 6 * X ^ 4) * G + (1 - 6 * X + X ^ 2)) = 0 := by
    linear_combination (q * (2 * q * G - (2 - X))) * D - 4 * q ^ 2 * dG * A +
      ((-6 * X ^ 5 + 8 * X ^ 3 - 6 * X ^ 2 - 2 * X + 2) * G + X ^ 3 - 6 * X ^ 2 + X) * A
  exact (mul_eq_zero.mp hX).resolve_left PowerSeries.X_ne_zero

/-- **Mathar's recurrence.** -/
theorem mathar (n : ℕ) (hn : 4 ≤ n) :
    (1 - (n : ℤ)) * a n + (5 * n - 11) * a (n - 1) + 2 * (5 - 2 * n) * a (n - 2) +
      (1 - n) * a (n - 3) + 2 * (2 * n - 5) * a (n - 4) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h := ode
  have e : (1 - 5 * X + 4 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * (X * d⁄dX G) +
      (-1 + 6 * X - 2 * X ^ 2 + 2 * X ^ 3 - 6 * X ^ 4) * G + (1 - 6 * X + X ^ 2) =
      X ^ 1 * d⁄dX G - (5 : ℤ) • (X ^ 2 * d⁄dX G) + (4 : ℤ) • (X ^ 3 * d⁄dX G) +
        X ^ 4 * d⁄dX G - (4 : ℤ) • (X ^ 5 * d⁄dX G) - G + (6 : ℤ) • (X ^ 1 * G) -
        (2 : ℤ) • (X ^ 2 * G) + (2 : ℤ) • (X ^ 3 * G) - (6 : ℤ) • (X ^ 4 * G) +
        (X ^ 0 - (6 : ℤ) • X ^ 1 + X ^ 2) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [e] at h
  have hc := congrArg (coeff (m + 4)) h
  simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, PowerSeries.coeff_X,
    coeff_derivative] at hc
  have h5 : (if 1 ≤ m then 4 * (coeff (m - 1 + 1) G * (((m - 1 : ℕ) : ℤ) + 1)) else 0) =
      4 * (m : ℤ) * coeff m G := by
    rcases m with _ | m
    · simp
    · simp; ring
  rw [h5] at hc
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
  simp only [a]
  push_cast
  linear_combination -hc

end A132364

#print axioms A132364.mathar
