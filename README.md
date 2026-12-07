# JustRH-Lean

Jimmie Adriazola's [*An Arithmetic Criterion for the Riemann Hypothesis*](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/blob/main/Paper_1_Arithmetic_Criterion/Paper_1_Arithmetic_Criterion.pdf) specializes the argument of Levent Alpöge and Claude to the Riemann zeta function. Theorem 6.2 proves that Hypothesis 6.1 implies the Riemann hypothesis. The [Lean statement and proof](JustRHLean/ArithmeticBound.lean) are

~~~lean
JustRH.arithmetic_rh : JustRH.OneShiftArithmetic → RiemannHypothesis
~~~

At each point of a sparse mesh, the hypothesis requires an upper bound on the arithmetic excess for one shift. It also requires the two character estimates for the same pair of primes on the window.

## Check the theorem

Install [elan](https://github.com/leanprover/elan), Git and Python 3. From the repository root, run

~~~sh
python3 scripts/prepare_upstream.py
lake exe cache get
lake build
lake env lean CheckPaper1.lean
~~~

The project pins Lean 4.37.0-rc2 and Mathlib revision 0c200c9b. The last command checks the type of the theorem and compares its axioms with propext, Classical.choice and Quot.sound. A successful check exits with status zero.

The preparation script retrieves 87 modules from the [Alpöge–Claude archive at revision 40e56bab](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005). These modules prove the truncated explicit formula and a zero count for Dirichlet characters. The script adjusts imports, heartbeat limits and proofs for this Mathlib version and checks the SHA-256 of every original and adapted file. If you already have the upstream sources, pass the directory containing Formalism to the script's --source option.

## Manuscript results

| Result | Lean file |
| --- | --- |
| §2. Window criterion and sparse sampling | [Criterion.lean](JustRHLean/Criterion.lean) |
| §3. Accounting inequality | [Accounting.lean](JustRHLean/Accounting.lean) |
| §4. Auxiliary field | [AuxiliaryField.lean](JustRHLean/AuxiliaryField.lean) |
| §§4–5. Four-character identity and counts on translates | [Weights.lean](JustRHLean/Weights.lean) |
| §5. Excess at one shift | [OneShift.lean](JustRHLean/OneShift.lean) |
| §6. One-shift arithmetic hypothesis and the deduction of RH | [ArithmeticBound.lean](JustRHLean/ArithmeticBound.lean) |

The separate existence proof for Proposition 4.2 remains open in Lean. Theorem 6.2 assumes the two estimates as part of Hypothesis 6.1. The [longer manuscript](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/tree/main/JustRH) describes the arithmetic construction.
