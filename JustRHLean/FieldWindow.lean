import JustRHLean.AuxiliaryField
import JustRHLean.Upstream.Development.AutomorphicArithmetic.MeanSquareBounds.Thin
import JustRHLean.Upstream.Development.AutomorphicArithmetic.MeanSquareBounds.Stage1Succ
import JustRHLean.Upstream.Development.AutomorphicArithmetic.MeanSquareBounds.CharOf
import JustRHLean.Upstream.Development.AutomorphicArithmetic.MeanSquareBounds.realDecomp
import JustRHLean.Upstream.Development.AutomorphicArithmetic.MeanSquareBounds.TwistPrim
import JustRHLean.Upstream.Development.AutomorphicArithmetic.MeanSquareBounds.IndUnique

/-!
# `prop:field-window` from the archive theorems

`JustRH.field_window_holds` has the statement of `JustRH.field_window` (AuxiliaryField.lean) and
proves it from the archive theorems `QH.thin`, `QH.stage1` and `QH.stage2` (ported under
`JustRHLean/Upstream/`):

* `field_window_of_stages` is an adapted copy of `field_window_of_inputs` in which the uses of
  `Prop53Input`, `TrivialDecayInput` and `thin_eventually` are replaced by `QH.thin ε 6 1 cstar`;
* `stage1_input` and `stage2_input` derive `Stage1Input ε J` and `Stage2Input ε J` from
  `QH.stage1` and `QH.stage2` with `N₀ = 8`, `τ = ε`, `K = J`, `η = 1/2`, `z' = Y^(ε/5) log² Y`.

Model work (Claude), 2026-12-07.
-/

set_option maxHeartbeats 4000000

namespace JustRH
open Real Filter DirichletCharacter
open Formalism.HermitianLattices.ZeroFreeRegionGL2

/-! ## The functions `G`, `G0`, `Gchi`, `Geta` -/

lemma G1_eq_G (y : ℝ) : G1 y = G y := by
  unfold G1 G; ring

lemma Gchi_eq_Geta {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) :
    Gchi χ y = Geta χ y := by
  simp only [Gchi, Geta, logDerivLAtOne]

lemma G0_eq_Geta {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (y : ℝ) :
    QH.G0 χ y = Geta χ y := by
  rw [QH.G0, if_neg hχ, Gchi_eq_Geta]

lemma G0_level_one (χ : DirichletCharacter ℂ 1) (y : ℝ) : QH.G0 χ y = (G y : ℂ) := by
  have : χ = 1 := Subsingleton.elim _ _
  rw [QH.G0, if_pos this, G1_eq_G]

lemma isRealChar_of_sq {N : ℕ} (χ : DirichletCharacter ℂ N) (h : χ ^ 2 = 1) : IsRealChar χ := by
  intro a
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have h2 : (χ u) ^ 2 = 1 := by
      have := congrArg (fun φ : DirichletCharacter ℂ N => φ u) h
      simpa [MulChar.pow_apply_coe] using this
    have h3 : (χ u - 1) * (χ u + 1) = 0 := by ring_nf; rw [h2]; ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [sub_eq_zero.1 h4]; simp
    · rw [eq_neg_of_add_eq_zero_left h4]; simp
  · rw [χ.map_nonunit ha]; simp

lemma div_le_of_thin {z : ℂ} {y r : ℝ} (hy : 0 < y) (h : ‖z‖ ≤ y * Real.exp (-(1 * r))) :
    ‖z‖ / y ≤ Real.exp (-r) := by
  rw [div_le_iff₀ hy]; simpa [mul_comm] using h

/-- Adapted copy of `field_window_of_inputs` (AuxiliaryField.lean): the uses of `Prop53Input`,
`TrivialDecayInput` and `thin_eventually` are replaced by `QH.thin ε 6 1 cstar`. -/
theorem field_window_of_stages (ε J : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 52)
    (hS1 : Stage1Input ε J) (hS2 : Stage2Input ε J) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, ∃ q d : ℕ, ∃ (_ : Fact q.Prime) (_ : Fact d.Prime),
      AuxPrimes q d ∧
      (∀ y ∈ Set.Icc U (U ^ J),
        ‖Geta (chiNeg q) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNeg d) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNegProd q d) y‖ ≤ y ^ (1 / 2 + ε)) ∧
      ∀ x ∈ Set.Icc U (U ^ J), ∀ e : ℕ, IsLeastPowTwoExp e (x ^ (2 + 8 * ε)) →
        ∀ ψ : AuxGal e →* ℂˣ, ∀ y : ℝ, Real.exp (x ^ (ε / 3)) / 3 ≤ y →
          ‖Gprim (chiPsi q d e ψ) y‖ / y ≤ Real.exp (-(x ^ (ε / 8))) := by
  obtain ⟨Y1, hS1⟩ := hS1
  obtain ⟨Y2, hS2⟩ := hS2
  obtain ⟨c8, hc8, hc8'⟩ := exists_c8
  set cstar := min (1 / 400 : ℝ) c8 with hcstar
  have hcs0 : 0 < cstar := lt_min (by norm_num) hc8
  have hcs1 : cstar ≤ 1 / 400 := min_le_left _ _
  have hcs2 : cstar ≤ c8 := min_le_right _ _
  obtain ⟨X0, hX0⟩ := QH.thin ε 6 1 cstar hε (by norm_num) one_pos hcs0
  refine ⟨max (max Y1 Y2) (max X0 (max 8 (Real.exp 3))), fun U hU => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hU
  obtain ⟨⟨hUY1, hUY2⟩, hUX0, hU8, hUe3⟩ := hU
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hlogU : 3 ≤ Real.log U := by
    have := Real.log_le_log (Real.exp_pos 3) hUe3; rwa [Real.log_exp] at this
  obtain ⟨q, hq, hq8, hqlo, hqhi, hqwin, hRZ1⟩ := hS1 U hUY1
  obtain ⟨d, hd, hd16, hqd, hdlo, hdhi, hdwin, hRZ2⟩ := hS2 U hUY2 q hq hq8 hqlo hqhi
  have hPU : 0 < U ^ (ε / 5) := Real.rpow_pos_of_pos hU0 _
  have hne : q ≠ d := by
    rintro rfl
    have : U ^ (ε / 5) * 9 ≤ U ^ (ε / 5) * Real.log U ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hPU.le
    linarith
  refine ⟨q, d, hq, hd, ⟨hne, hq8, hd16, hqd⟩, fun y hy => ?_, ?_⟩
  · exact ⟨hqwin y hy, (hdwin y hy).1, (hdwin y hy).2⟩
  intro x hx e he ψ y hy
  have hxU : U ≤ x := hx.1
  have hx8 : 8 ≤ x := by linarith
  have hxX0 : X0 ≤ x := by linarith
  have hlogx : 3 ≤ Real.log x := hlogU.trans (Real.log_le_log hU0 hxU)
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hlam := log_auxLevel_le (q := q) (d := d) (e := e) hε hε' hU1 hxU hq.out.pos hd.out.pos
    hqhi hdhi he hx8 hlogx
  have hP1 : 0 ≤ 6 * x ^ (ε / 5) * Real.log x ^ 2 := by positivity
  set χ := chiPsi q d e ψ
  unfold Gprim
  split_ifs with hcond
  · have h1 := hX0 x hxX0 1 (1 : DirichletCharacter ℂ 1) isPrimitive_one_level_one
      (by simpa using hP1) (fun _ h => absurd rfl h) y hy
    rw [G0_level_one] at h1
    exact div_le_of_thin hy0 h1
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set N := χ.conductor with hN
  set χ₀ := χ.primitiveCharacter
  have hp : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hN0 : N ≠ 0 := NeZero.ne N
  have hN2 : N ≠ 2 := prim_level_ne_two χ₀ hp
  have hN3 : 3 ≤ N := by omega
  have hdvd : N ∣ auxLevel q d e := χ.conductor_dvd_level
  have hlevel : auxLevel q d e = 2 ^ (e + 2) * (q * d) := by
    simp only [auxLevel, levelM]; ring
  have hlogN : Real.log N ≤ Real.log (auxLevel q d e) := by
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hN0)
    exact_mod_cast Nat.le_of_dvd (by simp [auxLevel, levelM, hq.out.pos, hd.out.pos]) hdvd
  have hzero : χ₀ ^ 2 = 1 → χ₀ ≠ 1 → QH.NoExc cstar χ₀ := by
    intro hsq _ β hβ1 hβ2
    have hreal : IsRealChar χ₀ := isRealChar_of_sq χ₀ hsq
    have hβ' : 1 - 1 / 400 < β := by linarith
    by_cases hdN : d ∣ N
    · exact hRZ2 N χ₀ hp hreal ⟨e + 2, hlevel ▸ hdvd⟩ hdN β hβ' hβ2
    have hcopd : Nat.Coprime d N := (Nat.Prime.coprime_iff_not_dvd hd.out).2 hdN
    have hN1 : N ∣ 2 ^ (e + 2) * q := by
      rw [hlevel, ← mul_assoc] at hdvd
      exact hcopd.symm.dvd_of_dvd_mul_right hdvd
    by_cases hqN : q ∣ N
    · exact hRZ1 N χ₀ hp hreal ⟨e + 2, hN1⟩ hqN β hβ' hβ2
    have hcopq : Nat.Coprime q N := (Nat.Prime.coprime_iff_not_dvd hq.out).2 hqN
    have hN2' : N ∣ 2 ^ (e + 2) := hcopq.symm.dvd_of_dvd_mul_right hN1
    have h8 : N ≤ 8 := real_prim_two_pow_le_eight χ₀ hp hreal (e + 2) hN2'
    exact hc8' N h8 χ₀ (prim_ne_one χ₀ hp hN3) β (by linarith) hβ2
  have hb := hX0 x hxX0 N χ₀ hp (hlogN.trans hlam) hzero y hy
  rw [G0_eq_Geta χ₀ (prim_ne_one χ₀ hp hN3)] at hb
  exact div_le_of_thin hy0 hb

/-! ## Characters: primitivity, real decomposition, boxes -/

lemma changeLevel_natCast {m n : ℕ} [NeZero m] (h : n ∣ m) (χ : DirichletCharacter ℂ n) (k : ℕ)
    (hk : k.Coprime m) : changeLevel h χ (k : ZMod m) = χ (k : ZMod n) := by
  have e := changeLevel_eq_cast_of_dvd χ h (ZMod.unitOfCoprime k hk)
  rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast h] at e
  exact e

lemma chiNeg_natCast_eq_J (q : ℕ) [Fact q.Prime] (n : ℕ) : chiNeg q (n : ZMod q) = QH.J q n := by
  rw [QH.J, ← jacobiSym.legendreSym.to_jacobiSym]
  simp [chiNeg, legendreSym]

lemma chiNeg_isPrimitive (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) : (chiNeg q).IsPrimitive := by
  unfold DirichletCharacter.IsPrimitive
  rcases (Nat.dvd_prime hq.out).1 (chiNeg q).conductor_dvd_level with h | h
  · exact absurd ((eq_one_iff_conductor_eq_one).2 h) (chiNeg_ne_one q hq2)
  · exact h

lemma one_apply_coprime {m : ℕ} (n : ℕ) (hn : n.Coprime m) :
    (1 : DirichletCharacter ℂ m) (n : ZMod m) = 1 := by
  rw [← ZMod.coe_unitOfCoprime n hn, MulChar.one_apply_coe]

/-- A primitive character agreeing with a character of level `K` off a finite set of primes has
level dividing `K`. -/
lemma prim_level_dvd {N K M : ℕ} [NeZero N] [NeZero K] (hM : M ≠ 0) (χ : DirichletCharacter ℂ N)
    (hp : χ.IsPrimitive) (φ : DirichletCharacter ℂ K)
    (h : ∀ n : ℕ, n.Coprime M → χ (n : ZMod N) = φ (n : ZMod K)) : N ∣ K := by
  have : NeZero φ.conductor := ⟨φ.conductor_ne_zero⟩
  have hφ : ∀ n : ℕ, n.Coprime K → φ.primitiveCharacter (n : ZMod φ.conductor) = φ (n : ZMod K) := by
    intro n hn
    have e := changeLevel_natCast φ.conductor_dvd_level φ.primitiveCharacter n hn
    rw [changeLevel_primitiveCharacter] at e
    exact e.symm
  have hs := QH.ind_unique N φ.conductor (M * K) χ φ.primitiveCharacter
    (Nat.mul_ne_zero hM (NeZero.ne K)) hp φ.primitiveCharacter_isPrimitive (fun n hn => by
      rw [h n (Nat.Coprime.coprime_mul_right_right hn), hφ n (Nat.Coprime.coprime_mul_left_right hn)])
  have hN : N = φ.conductor := congrArg Sigma.fst hs
  rw [hN]; exact φ.conductor_dvd_level

lemma sq_eq_one_of_isRealChar {N : ℕ} (χ : DirichletCharacter ℂ N) (h : IsRealChar χ) : χ ^ 2 = 1 := by
  ext u
  have := real_unit_sq h u
  have h2 := congrArg (fun v : ℂˣ => (v : ℂ)) this
  simp only [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one] at h2
  rw [MulChar.pow_apply_coe, h2, MulChar.one_apply_coe]

lemma coprime_two_pow_of_coprime_eight {n : ℕ} (j : ℕ) (h : n.Coprime 8) : n.Coprime (2 ^ j) :=
  Nat.Coprime.pow_right j (Nat.Coprime.coprime_dvd_right (by norm_num) h)

/-- A real character modulo `2^j` agrees on odd numbers with a character modulo `8`. -/
lemma real_two_pow_eight (j : ℕ) (ξ : DirichletCharacter ℂ (2 ^ j)) (hξ : ξ ^ 2 = 1) :
    ∃ ξ₈ : DirichletCharacter ℂ 8, ∀ n : ℕ, n.Coprime 8 → ξ (n : ZMod (2 ^ j)) = ξ₈ (n : ZMod 8) := by
  rcases le_total j 3 with hj | hj
  · refine ⟨changeLevel (pow_dvd_pow 2 hj) ξ, fun n hn => ?_⟩
    exact (changeLevel_natCast (m := 2 ^ 3) (pow_dvd_pow 2 hj) ξ n hn).symm
  · have hr : IsRealChar ξ := by
      intro a
      by_cases ha : IsUnit a
      · obtain ⟨u, rfl⟩ := ha
        have h2 : (ξ u) ^ 2 = 1 := by rw [← MulChar.pow_apply_coe, hξ, MulChar.one_apply_coe]
        have h3 : (ξ u - 1) * (ξ u + 1) = 0 := by ring_nf; rw [h2]; ring
        rcases mul_eq_zero.1 h3 with h4 | h4
        · rw [sub_eq_zero.1 h4]; simp
        · rw [eq_neg_of_add_eq_zero_left h4]; simp
      · rw [ξ.map_nonunit ha]; simp
    have hft : ξ.FactorsThrough (2 ^ 3) := by
      rw [factorsThrough_iff_ker_unitsMap (pow_dvd_pow 2 hj)]
      intro u hu
      rw [MonoidHom.mem_ker] at hu ⊢
      obtain ⟨w, rfl⟩ := ker_eight_sq hj u hu
      rw [map_pow, real_unit_sq hr]
    obtain ⟨hd, ξ₈, hξ₈⟩ := hft
    refine ⟨ξ₈, fun n hn => ?_⟩
    rw [hξ₈]
    exact changeLevel_natCast (n := 2 ^ 3) hd ξ₈ n (coprime_two_pow_of_coprime_eight j hn)

/-! Copied from `QH` (JustRHLean/Upstream/.../MeanSquareBounds/realDecomp.lean), where these three
lemmas are `private`: `real_split`, `real_prime`, `real_one_step`. -/

theorem fw_real_split (M p : ℕ) (h : M.Coprime p) (χ : DirichletCharacter ℂ (M * p))
    (hχ : χ ^ 2 = 1) :
    ∃ (ξ : DirichletCharacter ℂ M) (η : DirichletCharacter ℂ p), ξ ^ 2 = 1 ∧ η ^ 2 = 1 ∧
      ∀ n : ℕ, n.Coprime (M * p) →
        χ (n : ZMod (M * p)) = ξ (n : ZMod M) * η (n : ZMod p) := by
  let E : (ZMod (M * p))ˣ ≃* (ZMod M)ˣ × (ZMod p)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
  let φ : (ZMod M)ˣ × (ZMod p)ˣ →* ℂˣ := χ.toUnitHom.comp E.symm.toMonoidHom
  have hφ : ∀ x, ((φ x : ℂˣ) : ℂ) ^ 2 = 1 := by
    intro x
    have h1 : ((φ x : ℂˣ) : ℂ) = χ ((E.symm x : (ZMod (M * p))ˣ) : ZMod (M * p)) := by
      simp [φ]
    rw [h1, ← MulChar.pow_apply_coe, hχ, MulChar.one_apply_coe]
  refine ⟨MulChar.ofUnitHom (φ.comp (MonoidHom.inl _ _)),
    MulChar.ofUnitHom (φ.comp (MonoidHom.inr _ _)), ?_, ?_, ?_⟩
  · ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, MulChar.ofUnitHom_coe]
    exact hφ _
  · ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, MulChar.ofUnitHom_coe]
    exact hφ _
  · intro n hn
    have hM : n.Coprime M := Nat.Coprime.coprime_mul_right_right hn
    have hp : n.Coprime p := Nat.Coprime.coprime_mul_left_right hn
    have hE : E (ZMod.unitOfCoprime n hn) = (ZMod.unitOfCoprime n hM, ZMod.unitOfCoprime n hp) := by
      have hc : (ZMod.chineseRemainder h) (n : ZMod (M * p)) = ((n : ZMod M), (n : ZMod p)) := by
        rw [map_natCast]; rfl
      refine Prod.ext (Units.ext ?_) (Units.ext ?_)
      · exact congrArg Prod.fst hc
      · exact congrArg Prod.snd hc
    rw [← ZMod.coe_unitOfCoprime n hn, ← ZMod.coe_unitOfCoprime n hM,
      ← ZMod.coe_unitOfCoprime n hp, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe,
      ← Units.val_mul, MonoidHom.comp_apply φ, MonoidHom.comp_apply φ, ← map_mul]
    have : (MonoidHom.inl _ _ (ZMod.unitOfCoprime n hM) * MonoidHom.inr _ _ (ZMod.unitOfCoprime n hp)
        : (ZMod M)ˣ × (ZMod p)ˣ) = E (ZMod.unitOfCoprime n hn) := by
      rw [hE]; simp
    rw [this]
    simp [φ]

theorem fw_real_prime (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (η : DirichletCharacter ℂ p)
    (hη : η ^ 2 = 1) :
    ∃ a : ℕ, a ≤ 1 ∧ ∀ n : ℕ, n.Coprime p → η (n : ZMod p) = QH.J p n ^ a := by
  have := Fact.mk hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have key : ∀ θ : MulChar (ZMod p) ℂ, θ ^ 2 = 1 → θ ≠ 1 → θ g = -1 := by
    intro θ h1 hne
    have h3 : θ g ^ 2 = 1 := by rw [← MulChar.pow_apply_coe, h1, MulChar.one_apply_coe]
    rcases mul_self_eq_one_iff.mp (by rw [← sq]; exact h3 : θ g * θ g = 1) with h | h
    · exfalso
      apply hne
      rw [MulChar.eq_iff hg, h, MulChar.one_apply_coe]
    · exact h
  by_cases h1 : η = 1
  · refine ⟨0, by norm_num, fun n hn => ?_⟩
    rw [h1, pow_zero, ← ZMod.coe_unitOfCoprime n hn, MulChar.one_apply_coe]
  · refine ⟨1, le_rfl, fun n _ => ?_⟩
    let ψ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    have hψ1 : ψ ≠ 1 := by
      refine (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int _)).mpr ?_
      exact quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact h2)
    have hψ2 : ψ ^ 2 = 1 :=
      ((quadraticChar_isQuadratic (ZMod p)).comp _).sq_eq_one
    have he : η = ψ := by
      rw [MulChar.eq_iff hg, key η hη h1, key ψ hψ2 hψ1]
    rw [he, pow_one, QH.J, ← jacobiSym.legendreSym.to_jacobiSym]
    simp [ψ, legendreSym]

theorem fw_real_one_step (M p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hM : ¬ p ∣ M)
    (χ : DirichletCharacter ℂ (M * p)) (hχ : χ ^ 2 = 1) :
    ∃ (ξ : DirichletCharacter ℂ M) (a : ℕ), ξ ^ 2 = 1 ∧ a ≤ 1 ∧
      ∀ n : ℕ, n.Coprime (M * p) → χ (n : ZMod (M * p)) = ξ (n : ZMod M) * QH.J p n ^ a := by
  obtain ⟨ξ, η, h1, h3, h4⟩ :=
    fw_real_split M p ((Nat.Prime.coprime_iff_not_dvd hp).mpr hM).symm χ hχ
  obtain ⟨a, ha, h5⟩ := fw_real_prime p hp h2 η h3
  exact ⟨ξ, a, h1, ha, fun n hn => by
    rw [h4 n hn, h5 n (Nat.Coprime.coprime_mul_left_right hn)]⟩

/-! End of copied lemmas. -/

lemma not_dvd_two_pow {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (j : ℕ) : ¬ p ∣ 2 ^ j := by
  intro h
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))

/-- Real characters of level dividing `2^j q`, written as `ξ · J_q^a` with `ξ` modulo `8`. -/
lemma real_decomp_q (j q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ^ 2 = 1) (hN : N ∣ 2 ^ j * q) :
    ∃ ξ₈ : DirichletCharacter ℂ 8, ∃ a : ℕ, a ≤ 1 ∧
      ∀ n : ℕ, n.Coprime (8 * q) → χ (n : ZMod N) = ξ₈ (n : ZMod 8) * QH.J q n ^ a := by
  have : NeZero (2 ^ j * q) := ⟨Nat.mul_ne_zero (by positivity) hq.ne_zero⟩
  have hχ' : (changeLevel hN χ) ^ 2 = 1 := by rw [← map_pow, hχ, map_one]
  obtain ⟨ξ, a, hξ, ha, h⟩ :=
    fw_real_one_step (2 ^ j) q hq hq2 (not_dvd_two_pow hq hq2 j) (changeLevel hN χ) hχ'
  obtain ⟨ξ₈, h8⟩ := real_two_pow_eight j ξ hξ
  refine ⟨ξ₈, a, ha, fun n hn => ?_⟩
  have h8n : n.Coprime 8 := Nat.Coprime.coprime_mul_right_right hn
  have hqn : n.Coprime q := Nat.Coprime.coprime_mul_left_right hn
  have hc : n.Coprime (2 ^ j * q) :=
    Nat.Coprime.mul_right (coprime_two_pow_of_coprime_eight j h8n) hqn
  rw [← changeLevel_natCast hN χ n hc, h n hc, h8 n h8n]

/-- Real characters of level dividing `2^j q d`, written as `ξ · J_q^a · J_d^b`. -/
lemma real_decomp_qd (j q d : ℕ) (hq : q.Prime) (hd : d.Prime) (hq2 : q ≠ 2) (hd2 : d ≠ 2)
    (hqd : q ≠ d) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ^ 2 = 1) (hN : N ∣ 2 ^ j * (q * d)) :
    ∃ ξ₈ : DirichletCharacter ℂ 8, ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧
      ∀ n : ℕ, n.Coprime (8 * q * d) →
        χ (n : ZMod N) = ξ₈ (n : ZMod 8) * QH.J q n ^ a * QH.J d n ^ b := by
  have hN' : N ∣ 2 ^ j * q * d := by rwa [mul_assoc]
  have : NeZero (2 ^ j * q * d) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) hq.ne_zero) hd.ne_zero⟩
  have hdM : ¬ d ∣ 2 ^ j * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hd).1 h with h | h
    · exact not_dvd_two_pow hd hd2 j h
    · exact hqd ((Nat.prime_dvd_prime_iff_eq hd hq).1 h).symm
  have hχ' : (changeLevel hN' χ) ^ 2 = 1 := by rw [← map_pow, hχ, map_one]
  obtain ⟨ξ', b, hξ', hb, h⟩ := fw_real_one_step (2 ^ j * q) d hd hd2 hdM (changeLevel hN' χ) hχ'
  have : NeZero (2 ^ j * q) := ⟨Nat.mul_ne_zero (by positivity) hq.ne_zero⟩
  obtain ⟨ξ₈, a, ha, h2⟩ := real_decomp_q j q hq hq2 ξ' hξ' dvd_rfl
  refine ⟨ξ₈, a, b, ha, hb, fun n hn => ?_⟩
  have h8q : n.Coprime (8 * q) := Nat.Coprime.coprime_mul_right_right hn
  have h8n : n.Coprime 8 := Nat.Coprime.coprime_mul_right_right h8q
  have hqn : n.Coprime q := Nat.Coprime.coprime_mul_left_right h8q
  have hdn : n.Coprime d := Nat.Coprime.coprime_mul_left_right hn
  have hc : n.Coprime (2 ^ j * q * d) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (coprime_two_pow_of_coprime_eight j h8n) hqn) hdn
  rw [← changeLevel_natCast hN' χ n hc, h n hc, h2 n h8q]

lemma pow_apply_coprime {m : ℕ} (ψ : DirichletCharacter ℂ m) (a n : ℕ) (hn : n.Coprime m) :
    (ψ ^ a) (n : ZMod m) = ψ (n : ZMod m) ^ a := by
  rw [← ZMod.coe_unitOfCoprime n hn, MulChar.pow_apply_coe]

lemma zeroFreeBox_real {N : ℕ} [NeZero N] {Q : ℝ} (hQ : 0 ≤ Q) (χ : DirichletCharacter ℂ N)
    (h : ZeroFreeBox Q χ) (β : ℝ) (hβ : 1 - 1 / 400 < β) : LFunction χ β ≠ 0 :=
  h β (by simpa using hβ) (by simpa using hQ)

/-- `RealZeroFree q q` from the boxes of a good `q` (Corollary 5.13, case `q ∣ N`, `d ∤ N`). -/
lemma realZeroFree_of_goodQ (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) {C τ Y X z : ℝ}
    (hgood : QH.GoodQ 8 C τ Y X z q) : RealZeroFree q q := by
  intro N _ χ hp hr ⟨j, hj⟩ hqN β hβ1 hβ2
  obtain ⟨ξ₈, a, ha, h⟩ := real_decomp_q j q hq.out hq2 χ (sq_eq_one_of_isRealChar χ hr) hj
  have ha1 : a = 1 := by
    by_contra hne
    have ha0 : a = 0 := by omega
    have hN8 : N ∣ 8 := prim_level_dvd (M := 8 * q) (Nat.mul_ne_zero (by norm_num) hq.out.ne_zero) χ hp ξ₈
      (fun n hn => by rw [h n hn, ha0, pow_zero, mul_one])
    have hq8 : q ∣ 2 ^ 3 := hqN.trans hN8
    exact not_dvd_two_pow hq.out hq2 3 hq8
  subst ha1
  have hbox := hgood ξ₈ N χ ⟨hp, fun n hn => by rw [h n hn, pow_one]⟩
  exact zeroFreeBox_real (by positivity) χ hbox.1.2.2 β hβ1

/-- `RealZeroFree (q d) d` from the boxes of a good `d` (Corollary 5.13, case `d ∣ N`). -/
lemma realZeroFree_of_goodD (q d : ℕ) [hq : Fact q.Prime] [hd : Fact d.Prime] (hq2 : q ≠ 2)
    (hd2 : d ≠ 2) (hqd : q ≠ d) {C τ Y X z z' : ℝ}
    (hgood : QH.GoodD 8 C τ Y X z z' q d) : RealZeroFree (q * d) d := by
  intro N _ χ hp hr ⟨j, hj⟩ hdN β hβ1 hβ2
  obtain ⟨ξ₈, a, b, ha, hb, h⟩ :=
    real_decomp_qd j q d hq.out hd.out hq2 hd2 hqd χ (sq_eq_one_of_isRealChar χ hr) hj
  have hb1 : b = 1 := by
    by_contra hne
    have hb0 : b = 0 := by omega
    have : NeZero (8 * q) := ⟨Nat.mul_ne_zero (by norm_num) hq.out.ne_zero⟩
    let φ : DirichletCharacter ℂ (8 * q) :=
      changeLevel (dvd_mul_right 8 q) ξ₈ * (changeLevel (dvd_mul_left q 8) (chiNeg q)) ^ a
    have hN8 : N ∣ 8 * q := prim_level_dvd (M := 8 * q * d)
      (Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) hq.out.ne_zero) hd.out.ne_zero) χ hp φ (fun n hn => by
      have h8q : n.Coprime (8 * q) := Nat.Coprime.coprime_mul_right_right hn
      rw [h n hn, hb0, pow_zero, mul_one, MulChar.mul_apply, pow_apply_coprime _ a n h8q,
        changeLevel_natCast _ _ n h8q, changeLevel_natCast _ _ n h8q, chiNeg_natCast_eq_J])
    have hd8q := hdN.trans hN8
    rcases (Nat.Prime.dvd_mul hd.out).1 hd8q with h' | h'
    · exact not_dvd_two_pow hd.out hd2 3 h'
    · exact hqd ((Nat.prime_dvd_prime_iff_eq hd.out hq.out).1 h').symm
  subst hb1
  have hbox := hgood ξ₈ a ha N χ ⟨hp, fun n hn => by rw [h n hn, pow_one]⟩
  exact zeroFreeBox_real (by positivity) χ hbox.1.2.2 β hβ1

lemma window_of_goodQ (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) {C τ Y X z : ℝ}
    (hgood : QH.GoodQ 8 C τ Y X z q) :
    ∀ y ∈ Set.Icc Y X, ‖Geta (chiNeg q) y‖ ≤ y ^ (1 / 2 + τ) := by
  have hbox := hgood 1 q (chiNeg q) ⟨chiNeg_isPrimitive q hq2, fun n hn => by
    beta_reduce
    rw [one_apply_coprime n (Nat.Coprime.coprime_mul_right_right hn), one_mul,
      chiNeg_natCast_eq_J]⟩
  intro y hy
  rw [← Gchi_eq_Geta]
  exact hbox.2.2 y hy

lemma chiNegProd_natCast (q d : ℕ) [Fact q.Prime] [Fact d.Prime] (n : ℕ) (hn : n.Coprime (q * d)) :
    chiNegProd q d (n : ZMod (q * d)) = QH.J q n * QH.J d n := by
  unfold chiNegProd
  rw [MulChar.mul_apply, changeLevel_natCast _ _ n hn, changeLevel_natCast _ _ n hn,
    chiNeg_natCast_eq_J, chiNeg_natCast_eq_J]

lemma chiNegProd_isPrimitive (q d : ℕ) [hq : Fact q.Prime] [hd : Fact d.Prime] (hq2 : q ≠ 2)
    (hd2 : d ≠ 2) (hqd : q ≠ d) : (chiNegProd q d).IsPrimitive := by
  have hdq : ¬ d ∣ q := fun h => hqd ((Nat.prime_dvd_prime_iff_eq hd.out hq.out).1 h).symm
  obtain ⟨ψ, hψ, -, hψn⟩ := QH.twist_prim q d (chiNeg q) (chiNeg_isPrimitive q hq2) hd.out hd2 hdq
  have he : chiNegProd q d = ψ := by
    refine MulChar.ext fun u => ?_
    have hu : (((u : ZMod (q * d)).val : ℕ) : ZMod (q * d)) = u := ZMod.natCast_zmod_val _
    have hc : ((u : ZMod (q * d)).val).Coprime (q * d) := ZMod.val_coe_unit_coprime u
    rw [← hu, chiNegProd_natCast q d _ hc, hψn, chiNeg_natCast_eq_J]
  rw [he]; exact hψ

lemma window_of_goodD (q d : ℕ) [hq : Fact q.Prime] [hd : Fact d.Prime] (hq2 : q ≠ 2)
    (hd2 : d ≠ 2) (hqd : q ≠ d) {C τ Y X z z' : ℝ}
    (hgood : QH.GoodD 8 C τ Y X z z' q d) :
    ∀ y ∈ Set.Icc Y X, ‖Geta (chiNeg d) y‖ ≤ y ^ (1 / 2 + τ) ∧
      ‖Geta (chiNegProd q d) y‖ ≤ y ^ (1 / 2 + τ) := by
  have hb1 := hgood 1 0 zero_le_one d (chiNeg d) ⟨chiNeg_isPrimitive d hd2, fun n hn => by
    beta_reduce
    rw [one_apply_coprime n (Nat.Coprime.coprime_mul_right_right
      (Nat.Coprime.coprime_mul_right_right hn)), pow_zero, one_mul, one_mul,
      chiNeg_natCast_eq_J]⟩
  have hb2 := hgood 1 1 le_rfl (q * d) (chiNegProd q d) ⟨chiNegProd_isPrimitive q d hq2 hd2 hqd,
    fun n hn => by
      have h8 : n.Coprime 8 := Nat.Coprime.coprime_mul_right_right
        (Nat.Coprime.coprime_mul_right_right hn)
      have hqd' : n.Coprime (q * d) :=
        Nat.Coprime.coprime_dvd_right (Dvd.intro_left 8 (by ring)) hn
      beta_reduce
      rw [one_apply_coprime n h8, pow_one, one_mul, chiNegProd_natCast q d n hqd']⟩
  intro y hy
  rw [← Gchi_eq_Geta, ← Gchi_eq_Geta]
  exact ⟨hb1.2.2 y hy, hb2.2.2 y hy⟩


/-! ## The prime sets -/

lemma mem_ppset_of_log (q : ℕ) (hq : q.Prime) (z : ℝ) (h8 : q % 8 = 3) (hlo : z / 2 < Real.log q)
    (hhi : Real.log q ≤ z) : q ∈ QH.primePairSetFirst z := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  unfold QH.primePairSetFirst PPset
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hq.one_lt.le, Nat.le_floor ?_⟩, hq, by omega, ?_⟩
  · rw [← Real.exp_log hq0]; exact Real.exp_le_exp.mpr hhi
  · rw [← Real.exp_mul]
    exact (Real.lt_log_iff_exp_lt hq0).1 (by linarith)

lemma of_mem_ppset {q : ℕ} {z : ℝ} (h : q ∈ QH.primePairSetFirst z) :
    q.Prime ∧ q % 8 = 3 ∧ z / 2 < Real.log q ∧ Real.log q ≤ z := by
  unfold QH.primePairSetFirst PPset at h
  simp only [Finset.mem_filter, Finset.mem_Icc] at h
  obtain ⟨⟨-, hfl⟩, hp, hmod, hlt⟩ := h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
  have hle : (q : ℝ) ≤ Real.exp z :=
    (Nat.cast_le.mpr hfl).trans (Nat.floor_le (Real.exp_pos z).le)
  refine ⟨hp, by simpa using hmod, ?_, ?_⟩
  · rw [← Real.exp_mul] at hlt
    exact (Real.lt_log_iff_exp_lt hq0).2 (by convert hlt using 2; ring)
  · have := Real.log_le_log hq0 hle
    rwa [Real.log_exp] at this

lemma of_mem_primeSetTwoBounds {q d : ℕ} {z z' : ℝ} (h : d ∈ QH.primeSetTwoBounds z z' q) :
    d.Prime ∧ d % 16 = 7 ∧ q ∣ d + 1 ∧ z' / 2 < Real.log d ∧ Real.log d ≤ z' := by
  unfold QH.primeSetTwoBounds at h
  simp only [Finset.mem_filter, Finset.mem_Icc] at h
  obtain ⟨⟨-, hfl⟩, hp, hmod, hodd, hlt⟩ := h
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hp.pos
  have hle : (d : ℝ) ≤ Real.exp z' :=
    (Nat.cast_le.mpr hfl).trans (Nat.floor_le (Real.exp_pos z').le)
  refine ⟨hp, hmod, (Dvd.intro _ rfl : q ∣ oddM z q).trans hodd, ?_, ?_⟩
  · rw [← Real.exp_mul] at hlt
    exact (Real.lt_log_iff_exp_lt hd0).2 (by convert hlt using 2; ring)
  · have := Real.log_le_log hd0 hle
    rwa [Real.log_exp] at this

/-! ## `Stage1Input` and `Stage2Input` from `QH.stage1` and `QH.stage2` -/

theorem stage1_input (ε J : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 52) (hJ : 1 ≤ J) :
    Stage1Input ε J := by
  classical
  obtain ⟨C, -, H⟩ := QH.stage1
  obtain ⟨Y₀, hY⟩ := H ε ε J (1 / 2) 8 hε hε' hε hJ (by norm_num) (by norm_num)
  refine ⟨Y₀, fun Y hY0 => ?_⟩
  obtain ⟨hne, hbad⟩ := hY Y hY0
  have hex : ∃ q ∈ QH.primePairSetFirst (Y ^ (ε / 5)),
      QH.GoodQ 8 C ε Y (Y ^ J) (Y ^ (ε / 5)) q := by
    by_contra hno
    push_neg at hno
    have h1 := hbad _ subset_rfl hno
    have hpos : (0 : ℝ) < (QH.primePairSetFirst (Y ^ (ε / 5))).card := by
      exact_mod_cast hne.card_pos
    linarith
  obtain ⟨q, hqP, hgood⟩ := hex
  obtain ⟨hp, h8, hlo, hhi⟩ := of_mem_ppset hqP
  have hF : Fact q.Prime := ⟨hp⟩
  have hq2 : q ≠ 2 := by omega
  exact ⟨q, hF, h8, hlo, hhi, window_of_goodQ q hq2 hgood, realZeroFree_of_goodQ q hq2 hgood⟩

theorem stage2_input (ε J : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 52) (hJ : 1 ≤ J) :
    Stage2Input ε J := by
  classical
  obtain ⟨C, -, H⟩ := QH.stage2
  obtain ⟨Y₀, hY⟩ := H ε ε J (1 / 2) 8 hε hε' hε hJ (by norm_num) (by norm_num)
  refine ⟨max Y₀ 1, fun Y hYm q hq h8 hlo hhi => ?_⟩
  have hY0 : Y₀ ≤ Y := le_of_max_le_left hYm
  have hY1 : 1 ≤ Y := le_of_max_le_right hYm
  have hz'0 : 0 ≤ Y ^ (ε / 5) * Real.log Y ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
  have hJ2 : Y ^ (ε / 5) * Real.log Y ^ 2 ≤ J ^ 2 * (Y ^ (ε / 5) * Real.log Y ^ 2) :=
    le_mul_of_one_le_left hz'0 (by nlinarith)
  have hqP := mem_ppset_of_log q hq.out _ h8 hlo hhi
  obtain ⟨hne, hbad⟩ := hY Y hY0 _ le_rfl hJ2 q hqP
  have hex : ∃ d ∈ QH.primeSetTwoBounds (Y ^ (ε / 5)) (Y ^ (ε / 5) * Real.log Y ^ 2) q,
      QH.GoodD 8 C ε Y (Y ^ J) (Y ^ (ε / 5)) (Y ^ (ε / 5) * Real.log Y ^ 2) q d := by
    by_contra hno
    push_neg at hno
    have h1 := hbad _ subset_rfl hno
    have hpos : (0 : ℝ) <
        (QH.primeSetTwoBounds (Y ^ (ε / 5)) (Y ^ (ε / 5) * Real.log Y ^ 2) q).card := by
      exact_mod_cast hne.card_pos
    linarith
  obtain ⟨d, hdP, hgood⟩ := hex
  obtain ⟨hdp, h16, hqd1, hdlo, hdhi⟩ := of_mem_primeSetTwoBounds hdP
  have hF : Fact d.Prime := ⟨hdp⟩
  have hq2 : q ≠ 2 := by omega
  have hd2 : d ≠ 2 := by omega
  have hqd : q ≠ d := by omega
  exact ⟨d, hF, h16, hqd1, hdlo, hdhi, window_of_goodD q d hq2 hd2 hqd hgood,
    realZeroFree_of_goodD q d hq2 hd2 hqd hgood⟩

/-! ## `prop:field-window` -/

/-- JustRH §4, `prop:field-window` (the statement of `JustRH.field_window`), proved. -/
theorem field_window_holds (ε J : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 52) (hJ : 1 < J) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, ∃ q d : ℕ, ∃ (_ : Fact q.Prime) (_ : Fact d.Prime),
      AuxPrimes q d ∧
      (∀ y ∈ Set.Icc U (U ^ J),
        ‖Geta (chiNeg q) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNeg d) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNegProd q d) y‖ ≤ y ^ (1 / 2 + ε)) ∧
      ∀ x ∈ Set.Icc U (U ^ J), ∀ e : ℕ, IsLeastPowTwoExp e (x ^ (2 + 8 * ε)) →
        ∀ ψ : AuxGal e →* ℂˣ, ∀ y : ℝ, Real.exp (x ^ (ε / 3)) / 3 ≤ y →
          ‖Gprim (chiPsi q d e ψ) y‖ / y ≤ Real.exp (-(x ^ (ε / 8))) :=
  field_window_of_stages ε J hε hε' (stage1_input ε J hε hε' hJ.le) (stage2_input ε J hε hε' hJ.le)

end JustRH
