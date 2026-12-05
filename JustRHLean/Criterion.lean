import Mathlib

/-!
# JustRH, Section 2: an analytic criterion for the Riemann hypothesis

Statements only. Every `sorry` is a proof still to be written.
-/

noncomputable section

namespace JustRH

/-- The smoothed prime sum of JustRH, equation (2.1):
`G x = ∑_{n ≤ x} Λ(n) (x/n - 1) - x log x + (1 + γ) x`. -/
def G (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x / (n : ℝ) - 1))
    - x * Real.log x + (1 + Real.eulerMascheroniConstant) * x

/-- JustRH Section 2, window criterion (`thm:window-criterion`). -/
theorem window_criterion (θ lam C : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hlam : 1 < lam) (hC : 0 < C)
    (h : ∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∀ x ∈ Set.Icc Y (Y ^ lam), G x ≤ C * x ^ θ) :
    ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  sorry

/-- JustRH Section 2, RH criterion (`thm:rh-criterion`). -/
theorem rh_criterion (c : ℝ) (hc : 0 < c)
    (h : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ lam > 1, ∃ C > 0, ∀ Y₀ : ℝ, ∃ Y ≥ Y₀,
        ∀ x ∈ Set.Icc Y (Y ^ lam), G x ≤ C * x ^ (1 / 2 + c * ε)) :
    RiemannHypothesis := by
  sorry

/-- JustRH Section 2, sparse sampling (`lem:sparse-sampling`). -/
theorem sparse_sampling (θ lam κ C K : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hlam : 1 < lam) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hC : 0 < C) (hK : 0 < K)
    (h : ∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∃ (ν : ℕ) (x : ℕ → ℝ),
      x 0 = Y ∧ x ν = Y ^ lam ∧
      (∀ i < ν, x i < x (i + 1) ∧ x (i + 1) - x i ≤ K * x i ^ (1 - κ)) ∧
      (∀ i ≤ ν, G (x i) ≤ C * x i ^ θ)) :
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re ≤ θ := by
  sorry

end JustRH
