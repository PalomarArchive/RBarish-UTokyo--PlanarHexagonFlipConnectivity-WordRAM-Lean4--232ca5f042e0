module

import DeterministicFlipSolution
import WordRAM
import Kasteleyn
import NestedDissection
import FlipConnectivity

/-!
# Axiom audit

Prints the axioms of the 1 compared theorem (stated in `DeterministicFlipChallenge.lean`, proved by
`DeterministicFlipSolution.lean`) and of 26 further theorems of the libraries. Every report must
name only `propext`, `Classical.choice` and `Quot.sound` (or fewer). Run it with

    lake build && lake env lean Audit.lean
-/

-- The compared theorem
#print axioms FlipConnectivity.deterministic_pfaffian_test

-- Further theorems of the libraries
#print axioms Kasteleyn.pf_sq
#print axioms Kasteleyn.pf_eq_sum_of_adj
#print axioms Kasteleyn.pf_signedAdj_eq
#print axioms Kasteleyn.pf_signedAdj_one_eq
#print axioms Kasteleyn.det_signedAdj_eq
#print axioms Kasteleyn.exists_det_signedAdj_eq
#print axioms Kasteleyn.RotationSystem.isKasteleyn_kasteleynOrientation
#print axioms Kasteleyn.RotationSystem.exists_isKasteleyn
#print axioms Kasteleyn.Orient.orient_runsWithin
#print axioms Kasteleyn.Orient.orient_rotationSystem
#print axioms NestedDissection.DetMod.detMod_runsWithin
#print axioms NestedDissection.RandomPrime.error_le
#print axioms NestedDissection.RandomPrime.two_pow_le
#print axioms NestedDissection.DetMod.build_runsWithin
#print axioms NestedDissection.DetMod.signs_build_detMod
#print axioms NestedDissection.DetMod.signs_runsWithin
#print axioms WordRAM.Program.isWord_of_all
#print axioms WordRAM.Machine.Stmt.compile_wordOnly
#print axioms WordRAM.Machine.Stmt.isWord_compile_halt
#print axioms FlipConnectivity.deterministic_steps_le
#print axioms FlipConnectivity.nth_prime_le
#print axioms FlipConnectivity.Spec.PlaneHexGraph.two_mul_card_edges_le
#print axioms FlipConnectivity.Primality.isPrime_runsWithin
#print axioms FlipConnectivity.PfaffianRun.pfaffian_test
#print axioms FlipConnectivity.PlaneHexGraph.parity_decision
#print axioms FlipConnectivity.PlaneHexGraph.flipConnected_iff_unenclosed
