module

public import FlipConnectivity.Plane.Short

/-!
# Reaching the outer face along a face

`perm_pow_succ_apply`: `(σ ^ (i + 1)) d = σ ((σ ^ i) d)` for a permutation `σ`. For a hexagonal
plane graph `X`, `PlaneHexGraph.reaches_of_pow`: if the dart `next^i a` reaches the outer face
without crossing an edge on which `M` and `F` differ (`PlaneHexGraph.Reaches`), so does `a`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FlipConnectivity

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem perm_pow_succ_apply {D : Type*} (σ : Equiv.Perm D) (i : ℕ) (d : D) :
    (σ ^ (i + 1)) d = σ ((σ ^ i) d) := by
  rw [pow_succ', Equiv.Perm.mul_apply]

namespace PlaneHexGraph

variable (X : PlaneHexGraph G)

variable {M F : G.Subgraph}

theorem reaches_of_pow (i : ℕ) {a : G.Dart} (hb : X.Reaches M F ((X.next ^ i) a)) :
    X.Reaches M F a := by
  induction i with
  | zero => simpa using hb
  | succ i ih =>
    rw [perm_pow_succ_apply] at hb
    exact ih (Reaches.head (Or.inl rfl) hb)

end PlaneHexGraph

end FlipConnectivity
