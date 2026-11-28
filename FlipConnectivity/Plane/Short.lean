module

public import FlipConnectivity.Plane.Heights

/-!
# Faces of the combinatorial map

`PlaneHexGraph.face_eq_iff`: a dart `y` lies on the face of the combinatorial map of a hexagonal
plane graph through `x` (`HexSystem.cmap`) iff `x` and `y` are in the same cycle of `next`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FlipConnectivity

open Finset HexSystem Module

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace PlaneHexGraph

variable (X : PlaneHexGraph G)

theorem face_eq_iff (x y : G.Dart) : y ∈ X.cmap.face x ↔ X.next.SameCycle x y := by
  rw [X.cmap_face, faceOf_eq_orbitOf, mem_orbitOf]; rfl

end PlaneHexGraph

end FlipConnectivity
