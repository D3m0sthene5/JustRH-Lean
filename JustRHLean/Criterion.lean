import Mathlib

/-!
# JustRH, Section 2: an analytic criterion for the Riemann hypothesis

Every `sorry` is a proof still to be written.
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

/-- Under the window bounds of `rh_criterion`, every zero of `ζ` other than `s = 1`
satisfies `re s ≤ 1/2`. -/
theorem re_le_half_of_windows (c : ℝ) (hc : 0 < c)
    (h : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ lam : ℝ, 1 < lam ∧ ∃ C : ℝ, 0 < C ∧ ∀ Y₀ : ℝ, ∃ Y ≥ Y₀,
        ∀ x ∈ Set.Icc Y (Y ^ lam), G x ≤ C * x ^ (1 / 2 + c * ε))
    {s : ℂ} (hs : riemannZeta s = 0) (hs1 : s ≠ 1) : s.re ≤ 1 / 2 := by
  obtain ⟨ε₀, hε₀, hwin⟩ := h
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  -- choose ε with c ε ≤ min (a - 1/2) (1/4) and ε < ε₀
  have hm : 0 < min (a - 1 / 2) (1 / 4 : ℝ) := lt_min (by linarith) (by norm_num)
  set ε : ℝ := min (ε₀ / 2) (min (a - 1 / 2) (1 / 4) / c) with hε_def
  have hε : 0 < ε := by
    rw [hε_def]; exact lt_min (by linarith) (div_pos hm hc)
  have hεε₀ : ε < ε₀ := by
    rw [hε_def]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεle : ε ≤ min (a - 1 / 2) (1 / 4) / c := by
    rw [hε_def]; exact min_le_right _ _
  have hcε : ε * c ≤ min (a - 1 / 2) (1 / 4) := (le_div_iff₀ hc).mp hεle
  have hma : min (a - 1 / 2) (1 / 4 : ℝ) ≤ a - 1 / 2 := min_le_left _ _
  have hmq : min (a - 1 / 2) (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
  have hcomm : c * ε = ε * c := mul_comm c ε
  obtain ⟨lam, hlam, C, hC, hY⟩ := hwin ε hε hεε₀
  have hθ0 : 0 ≤ 1 / 2 + c * ε := by
    have := mul_pos hc hε; linarith
  have hθ1 : 1 / 2 + c * ε < 1 := by linarith
  have key := window_criterion (1 / 2 + c * ε) lam C hθ0 hθ1 hlam hC hY
  by_contra hlt
  push Not at hlt
  exact key s (by linarith) hs1 hs

/-- JustRH Section 2, RH criterion (`thm:rh-criterion`). -/
theorem rh_criterion (c : ℝ) (hc : 0 < c)
    (h : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ lam : ℝ, 1 < lam ∧ ∃ C : ℝ, 0 < C ∧ ∀ Y₀ : ℝ, ∃ Y ≥ Y₀,
        ∀ x ∈ Set.Icc Y (Y ^ lam), G x ≤ C * x ^ (1 / 2 + c * ε)) :
    RiemannHypothesis := by
  unfold RiemannHypothesis
  intro s hs htriv hs1
  -- a nontrivial zero lies in re s > 0
  have hre_pos : 0 < s.re := by
    by_contra hle
    push Not at hle
    exact htriv ((riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hs)
  have hnat : ∀ n : ℕ, s ≠ -n := by
    intro n hn
    have hre : s.re = -(n : ℝ) := by rw [hn]; simp
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  -- the functional equation makes 1 - s a zero as well
  have hzero' : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_one_sub hnat hs1, hs, mul_zero]
  have hne' : 1 - s ≠ 1 := by
    intro h1
    have hs0 : s = 0 := by linear_combination -h1
    rw [hs0] at hre_pos
    simp at hre_pos
  have h1 := re_le_half_of_windows c hc h hs hs1
  have h2 := re_le_half_of_windows c hc h hzero' hne'
  rw [Complex.sub_re, Complex.one_re] at h2
  exact le_antisymm h1 (by linarith)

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
