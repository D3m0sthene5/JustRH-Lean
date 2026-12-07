import JustRHLean.FieldWindow

open JustRH in
example (ε J : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 52) (hJ : 1 < J) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, ∃ q d : ℕ, ∃ (_ : Fact q.Prime) (_ : Fact d.Prime),
      AuxPrimes q d ∧
      (∀ y ∈ Set.Icc U (U ^ J),
        ‖Geta (chiNeg q) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNeg d) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNegProd q d) y‖ ≤ y ^ (1 / 2 + ε)) ∧
      ∀ x ∈ Set.Icc U (U ^ J), ∀ e : ℕ, IsLeastPowTwoExp e (x ^ (2 + 8 * ε)) →
        ∀ ψ : AuxGal e →* ℂˣ, ∀ y : ℝ, Real.exp (x ^ (ε / 3)) / 3 ≤ y →
          ‖Gprim (chiPsi q d e ψ) y‖ / y ≤ Real.exp (-(x ^ (ε / 8))) :=
  JustRH.field_window_holds ε J hε hε' hJ

/-- The statement of `JustRH.field_window_holds` is the type of `JustRH.field_window`. -/
example : type_of% @JustRH.field_window = type_of% @JustRH.field_window_holds := rfl

/-- info: 'JustRH.field_window_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.field_window_holds
