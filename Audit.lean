/-
  Audit.lean — machine-pinned axiom footprints for the headline theorems.

  Every theorem sits on exactly the three standard axioms (the Mathlib
  baseline). The pins would catch: `sorryAx` (a sorry anywhere in the
  dependency cone), `Lean.ofReduceBool` (a native_decide), and — the check
  that matters most here — Foundation's two *declared axioms* for concrete
  Δ₁-definability instances (`ISigma1_delta1Definable`,
  `PA_delta1Definable` in its `Examples.lean`). This artifact stays
  parametric precisely so those never enter the cone; the build fails if
  they ever do.
-/
import Loeb

/-- info: 'LoebObstacle.instance_trust_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoebObstacle.instance_trust_free

/-- info: 'LoebObstacle.selftrust_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoebObstacle.selftrust_collapse

/-- info: 'LoebObstacle.checker_swap_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoebObstacle.checker_swap_collapse

/-- info: 'LoebObstacle.trust_forces_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoebObstacle.trust_forces_descent

/-- info: 'LoebObstacle.consistent_unreflective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoebObstacle.consistent_unreflective

/-- info: 'LoebObstacle.selftrust_collapse_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoebObstacle.selftrust_collapse_arith

/-- info: 'LoebObstacle.checker_swap_collapse_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoebObstacle.checker_swap_collapse_arith

/-- info: 'LoebObstacle.trust_forces_descent_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoebObstacle.trust_forces_descent_arith
