module

public import FlipConnectivity.Map.Graph
public import FlipConnectivity.Map.Period

/-!
# Local facts about hexagons

A hexagon `H` of a hexagon system whose hexagons are faces is the orbit of any of its darts under
`next`; it has six darts with six distinct tails, so it contains exactly one dart leaving each of
its vertices, `next` maps it to itself, and it never contains both darts of an edge.

`HexSystem.Sectors`: two distinct hexagons through a common vertex leave it by darts `x`, `x'` with
`x' = rot x` or `x = rot x'`, but not both.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FlipConnectivity

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace HexSystem

variable (P : HexSystem G)

/-- Every hexagon is a face (the face of each of its darts). -/
def HexesAreFaces : Prop := ∀ H ∈ P.hexes, ∀ x ∈ H, faceOf P.rot x = H

section Faces

variable {P}

theorem faceOf_rot_symm (x : G.Dart) : faceOf P.rot (P.rot x.symm) = faceOf P.rot x := by
  rw [faceOf_eq_orbitOf, faceOf_eq_orbitOf]
  exact orbitOf_apply (faceNext P.rot) x

theorem next_mem (hf : P.HexesAreFaces) {H : Finset G.Dart} (hH : H ∈ P.hexes) {x : G.Dart}
    (hx : x ∈ H) : P.next x ∈ H := by
  rw [← hf H hH x hx, faceOf_eq_orbitOf]
  show faceNext P.rot x ∈ orbitOf (faceNext P.rot) x
  rw [mem_orbitOf]; exact ⟨1, by simp⟩

theorem tail_injOn {H : Finset G.Dart} (hH : H ∈ P.hexes) :
    Set.InjOn (fun d : G.Dart => d.fst) H := by
  have h := P.hexagon H hH
  exact Finset.card_image_iff.1 (by rw [h.1, h.2])

/-- `next` is injective on darts, and on a hexagon two darts with the same tail are equal. -/
theorem eq_of_fst_eq {H : Finset G.Dart} (hH : H ∈ P.hexes) {x y : G.Dart} (hx : x ∈ H)
    (hy : y ∈ H) (h : x.fst = y.fst) : x = y := P.tail_injOn hH hx hy h

/-- If `rot` fixes no dart, a hexagon never contains both darts of an edge. -/
theorem symm_not_mem (hf : P.HexesAreFaces) (hrot : ∀ d, P.rot d ≠ d) {H : Finset G.Dart}
    (hH : H ∈ P.hexes) {x : G.Dart} (hx : x ∈ H) : x.symm ∉ H := by
  intro hs
  have h1 := P.next_mem hf hH hx
  have : P.next x = x.symm := P.eq_of_fst_eq hH h1 hs (by rw [P.next_fst]; rfl)
  have h2 : P.rot x.symm = x.symm := by rw [← P.next_eq]; exact this
  exact hrot _ h2

end Faces

/-- Two distinct hexagons through a common vertex leave it by consecutive darts of the rotation. -/
def Sectors : Prop :=
  ∀ H ∈ P.hexes, ∀ H' ∈ P.hexes, H ≠ H' → ∀ x ∈ H, ∀ x' ∈ H', x.fst = x'.fst →
    (x' = P.rot x ∧ x ≠ P.rot x') ∨ (x = P.rot x' ∧ x' ≠ P.rot x)

end HexSystem

end FlipConnectivity
