# JustRH-Lean

A Lean 4 formalization of the manuscript *On Alpöge's Proof of the
Riemann Hypothesis* by Jimmie Adriazola (Arizona State University),
the working manuscript `JustRH/main.pdf` in
[RH-Alpoge-Reconstruction](https://github.com/jimjamzola/RH-Alpoge-Reconstruction).

The proof of the Riemann hypothesis is due to Levent Alpöge and Claude,
and its formal proof was verified in Lean. JustRH is a human-readable
account along Alpöge's route. It proves the reduction of the Riemann
hypothesis to an arithmetic bound in full (Part I) and states each step
of Part II that it does not prove as a *landmine*.

## Aim

The first target is one Lean theorem whose conclusion is Mathlib's
`RiemannHypothesis` and whose hypotheses are the landmines of JustRH.
Each landmine enters as an explicit hypothesis of that theorem, never as
an `axiom`, so `#print axioms` on the final theorem lists only Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The
second target is to discharge the landmines one at a time.

## Status

The proofs of the §2 window criterion and sparse sampling still use `sorry`.

| JustRH | Lean declaration | Status |
|---|---|---|
| (2.1), the smoothed prime sum $G$ | `JustRH.G` | defined |
| §2, window criterion | `JustRH.window_criterion` | stated |
| §2, criterion for RH | `JustRH.rh_criterion` | proved from the window criterion |
| §2, sparse sampling | `JustRH.sparse_sampling` | stated |
| §3, accounting inequality | [`JustRH.accounting`](JustRHLean/Accounting.lean) | proved from the seven inequalities in the proposition |

## Building

Install Lean with [elan](https://github.com/leanprover/elan), then

~~~
git clone https://github.com/jimjamzola/JustRH-Lean.git
cd JustRH-Lean
lake exe cache get
lake build
~~~

`lake exe cache get` downloads the compiled Mathlib, so Mathlib never
has to be built locally. The build pins the Lean and Mathlib versions in
`lean-toolchain` and `lakefile.toml`.
