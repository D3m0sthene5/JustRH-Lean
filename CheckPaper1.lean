import JustRHLean.ArithmeticBound

example : JustRH.OneShiftArithmetic → RiemannHypothesis := JustRH.arithmetic_rh

/-- info: 'JustRH.arithmetic_rh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.arithmetic_rh
