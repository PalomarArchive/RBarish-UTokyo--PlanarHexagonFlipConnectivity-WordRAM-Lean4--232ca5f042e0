module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Hexagonal plane graphs, perfect matchings and enclosed defects

The basic definitions of the library.

## Drawings as rotation systems

The graph is a Mathlib `SimpleGraph` on a finite vertex type. A dart (`G.Dart`) is an edge with a
direction. A drawing of the graph on an orientable surface is recorded combinatorially, as a
*rotation system*: a permutation `rot` of the darts that maps each dart to a dart with the same tail
and cycles through all darts leaving each vertex (the cyclic order of the edges around the vertex).
The faces of the drawing are the orbits of `faceNext rot d = rot d.symm`: if `d` runs along the
boundary of a face, `faceNext rot d` is the next dart along that boundary. A face is recorded as the
`Finset` of its darts. Euler's formula `|V| + |F| = |E| + 2` (`F` the set of faces) says that the
surface is the plane. That rotation systems correspond to drawings on surfaces is classical
(Heffter, Edmonds, Ringel) and is not part of this file.

## Hexagonal plane graphs

* A *hexagon system* (`HexSystem`) is a rotation system with a designated set `hexes` of dart sets,
  each a hexagon: six darts with six distinct tails. The structure does not require them to be
  faces; the results about hexagon systems assume it where they need it (`HexesAreFaces`).
* A *hexagonal plane graph* (`PlaneHexGraph`) is a hexagon system in the plane with a designated
  outer face and a designated set of other faces, the *defects* (holes, and faces that are not
  hexagons), whose hexagons are exactly the remaining faces (`hexes_eq`): every face other than the
  outer face and the defects is a hexagon. The graph is 2-connected, every vertex has degree two or
  three, and a vertex of degree two lies on the outer face or on a defect.
* Perfect matchings are those of Mathlib (`Subgraph.IsPerfectMatching`). A hexagonal face is
  *alternating* in `M` (`HexSystem.IsAlternating`) if every other edge around it is in `M`;
  *flipping* it (`flip M {H}`) exchanges the edges of `M` around it for the other three
  (`PlaneHexGraph.HexFaceFlip`). The graph is *flip connected* (`PlaneHexGraph.FlipConnected`) if
  every perfect matching is reached from every other by a finite sequence of hexagonal face flips:
  the flip graph of the perfect matchings is connected.
* *No alternating cycle encloses a defect* (`PlaneHexGraph.Unenclosed`). The edges on which two
  perfect matchings differ form disjoint cycles, alternating in both; every alternating cycle of a
  perfect matching arises in this way. The hypothesis is stated through that description, without
  mentioning cycles or regions: for any two perfect matchings, from every defect one can reach the
  outer face by walking along face boundaries and crossing only edges on which the two matchings
  agree. `AlternatingCycle` and `PlaneHexGraph.Encloses` state the same with explicit cycles.
-/

@[expose] public section

namespace FlipConnectivity

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## Rotation systems and faces -/

/-- Reversal of darts, sending `d` to `d.symm`, as a permutation of the darts of `G`. -/
def dartReverse (G : SimpleGraph V) : Equiv.Perm G.Dart :=
  Function.Involutive.toPerm _ SimpleGraph.Dart.symm_involutive

/-- The face permutation of a rotation `rot`: `faceNext rot d = rot d.symm`. If `d` runs along
the boundary of a face, `faceNext rot d` is the next dart along that boundary. -/
def faceNext (rot : Equiv.Perm G.Dart) : Equiv.Perm G.Dart :=
  (dartReverse G).trans rot

open Classical in
/-- The face through the dart `d`: the set of darts on its boundary (the orbit of `d` under
`faceNext rot`). -/
noncomputable def faceOf (rot : Equiv.Perm G.Dart) (d : G.Dart) : Finset G.Dart :=
  {d' | (faceNext rot).SameCycle d d'}

/-- The set of faces of the drawing given by `rot`. -/
noncomputable def faces (rot : Equiv.Perm G.Dart) : Finset (Finset G.Dart) :=
  univ.image (faceOf rot)

/-- A *hexagon system*: a drawing of `G` on an orientable surface, given by a rotation system, with
a designated set `hexes` of dart sets, each a hexagon.

* `rot` maps every dart to a dart with the same tail (`rot_fst`), and the darts leaving a vertex
  form a single cycle of `rot` (`rot_sameCycle`): a cyclic order of the edges at each vertex.
* every hexagon is bounded by six darts with six distinct tails (`hexagon`).

The structure does not require the hexagons to be faces: `PlaneHexGraph` does (`hexes_eq`), and
the results stated for hexagon systems assume it where they need it (`HexesAreFaces`). -/
structure HexSystem (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- The rotation: the next dart around the common tail. -/
  rot : Equiv.Perm G.Dart
  /-- `rot` preserves the tail of a dart. -/
  rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- The darts leaving a vertex form one cycle of `rot`. -/
  rot_sameCycle : ∀ d d' : G.Dart, d.fst = d'.fst → rot.SameCycle d d'
  /-- The designated hexagons, as sets of darts. -/
  hexes : Finset (Finset G.Dart)
  /-- Every designated hexagon has six darts with six distinct tails. -/
  hexagon : ∀ H ∈ hexes, H.card = 6 ∧ (H.image (fun d : G.Dart => d.fst)).card = 6

namespace HexSystem

variable (P : HexSystem G)

/-- The successor of a dart along the boundary of its face. -/
def next : Equiv.Perm G.Dart := faceNext P.rot

/-- The face `H` is *alternating* in `M`: for every boundary dart `d` of `H`,
exactly one of the edge of `d` and the next edge along the boundary is a matched edge of `M`. -/
def IsAlternating (M : G.Subgraph) (H : Finset G.Dart) : Prop :=
  ∀ d ∈ H, (M.Adj d.fst d.snd ↔ ¬ M.Adj (P.next d).fst (P.next d).snd)

end HexSystem

/-- The edge joining `u` and `v` lies on the boundary of a face of the set `S`. -/
def OnBoundary (S : Finset (Finset G.Dart)) (u v : V) : Prop :=
  ∃ H ∈ S, ∃ d ∈ H, (d.fst = u ∧ d.snd = v) ∨ (d.fst = v ∧ d.snd = u)

/-- The *flip* of `N` along `S`: the edges of `G` on the boundary of a face of `S` are matched
exactly when they are unmatched in `N`, and all other edges are as in `N`. For a set `S` of pairwise
disjoint alternating hexagons of a perfect matching `N`, this exchanges the three matched edges of
every hexagon of `S` for the three unmatched edges between them. -/
def flip (N : G.Subgraph) (S : Finset (Finset G.Dart)) : G.Subgraph where
  verts := Set.univ
  Adj u v := G.Adj u v ∧ (N.Adj u v ↔ ¬ OnBoundary S u v)
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm := { symm := fun u v h => And.intro h.1.symm (by
    have hS : OnBoundary S v u ↔ OnBoundary S u v :=
      exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
        and_congr_right fun _ => or_comm
    rw [N.adj_comm, hS]; exact h.2) }

/-! ## Hexagonal plane graphs: plane graphs whose inner faces are hexagons or defects -/

/-- `G` is *2-connected*: it has at least three vertices, it is connected, and it stays connected
after the removal of any single vertex. -/
def TwoConnected (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, (G.induce {w : V | w ≠ v}).Connected

/-- A *hexagonal plane graph*: a plane graph with a designated outer face and designated defects,
all other faces being hexagons.

* Euler's formula `|V| + |F| = |E| + 2` holds (`euler`): the drawing is in the plane.
* `outer` is a face, the outer face; `defects` is a set of other faces (holes, and faces
  that are not hexagons); the designated hexagons are exactly the remaining faces (`hexes_eq`),
  each with six darts and six distinct tails (`HexSystem.hexagon`).
* `G` is 2-connected, every vertex has two or three neighbours, and a vertex with two neighbours
  lies on the outer face or on a defect. -/
structure PlaneHexGraph (G : SimpleGraph V) [DecidableRel G.Adj] extends HexSystem G where
  /-- Euler's formula: the drawing is in the plane. -/
  euler : Fintype.card V + (faces rot).card = G.edgeFinset.card + 2
  /-- The outer face. -/
  outer : Finset G.Dart
  outer_mem : outer ∈ faces rot
  /-- The defects: holes and faces that are not hexagons. -/
  defects : Finset (Finset G.Dart)
  defects_subset : defects ⊆ (faces rot).erase outer
  /-- The hexagons are the faces that are neither the outer face nor defects. -/
  hexes_eq : hexes = (faces rot).erase outer \ defects
  /-- `G` is 2-connected. -/
  twoConnected : TwoConnected G
  /-- Every vertex has two or three neighbours. -/
  degree_two_or_three : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3
  /-- A vertex with two neighbours lies on the outer face or on a defect. -/
  degree_two : ∀ v : V, G.degree v = 2 →
    v ∈ outer.image (fun d : G.Dart => d.fst) ∨
      ∃ D ∈ defects, v ∈ D.image (fun d : G.Dart => d.fst)

namespace PlaneHexGraph

variable (X : PlaneHexGraph G)

/-- One step of a walk on darts that does not cross an edge on which `M` and `M'` differ: from a
dart `d` either to the next dart of the same face, or to the reverse dart `d.symm`, which lies on
the face across the edge of `d`, provided that edge is matched in both of `M`, `M'` or in
neither. -/
def Step (M M' : G.Subgraph) (d e : G.Dart) : Prop :=
  e = X.next d ∨ (e = d.symm ∧ (M.Adj d.fst d.snd ↔ M'.Adj d.fst d.snd))

/-- **No alternating cycle encloses a defect.** For any two perfect matchings `M`, `M'`, every
dart of every defect is joined to a dart of the outer face by steps that never cross an edge on
which `M` and `M'` differ. The edges on which `M` and `M'` differ form disjoint cycles, the
alternating cycles of `M` that are flipped to obtain `M'`, and every alternating cycle of `M`
arises in this way; a face is cut off from the outer face exactly when one of these cycles
encloses it. -/
def Unenclosed : Prop :=
  ∀ M M' : G.Subgraph, M.IsPerfectMatching → M'.IsPerfectMatching →
    ∀ D ∈ X.defects, ∀ d ∈ D, ∃ e ∈ X.outer, Relation.ReflTransGen (X.Step M M') d e

end PlaneHexGraph

/-! ## Alternating cycles -/

/-- An *alternating cycle* of a perfect matching `M`: a cycle of `G` whose edges are alternately
matched and unmatched in `M` (at every vertex of the cycle, exactly one of its two edges on the
cycle is in `M`). -/
def AlternatingCycle (M : G.Subgraph) {u : V} (Z : G.Walk u u) : Prop :=
  Z.IsCycle ∧ Z.toSubgraph.spanningCoe.IsAlternating M.spanningCoe

namespace PlaneHexGraph

variable (X : PlaneHexGraph G)

/-- One step of a walk on darts that does not cross an edge of the cycle `Z`: from a dart `d` to
the next dart of the same face, or to the reverse dart `d.symm` if the edge of `d` is not on `Z`. -/
def AvoidStep {u : V} (Z : G.Walk u u) (d e : G.Dart) : Prop :=
  e = X.next d ∨ (e = d.symm ∧ ¬ d.edge ∈ Z.edges)

/-- The cycle `Z` *encloses* the face `D`: no dart of `D` is joined to a dart of the outer face by
steps that do not cross an edge of `Z`. -/
def Encloses {u : V} (Z : G.Walk u u) (D : Finset G.Dart) : Prop :=
  ∀ d ∈ D, ∀ e ∈ X.outer, ¬ Relation.ReflTransGen (X.AvoidStep Z) d e

end PlaneHexGraph

/-! ## Flip connectivity -/

namespace PlaneHexGraph

variable (X : PlaneHexGraph G)

/-- **One hexagon flip.** A hexagon `H` of `X` is alternating in `M` (exactly one of any two
consecutive edges of `H` lies in `M`; for a perfect matching, three of the six edges of `H`), and
`M'` is obtained by exchanging the edges of `H` in `M` for the others. -/
def HexFaceFlip (M M' : G.Subgraph) : Prop :=
  ∃ H ∈ X.hexes, X.IsAlternating M H ∧ M' = flip M {H}

/-- **Flip connectivity.** Any perfect matching `M'` is reached from any perfect matching `M` by a
finite sequence of hexagon flips: the flip graph of the perfect matchings is connected. -/
def FlipConnected : Prop :=
  ∀ M M' : G.Subgraph, M.IsPerfectMatching → M'.IsPerfectMatching →
    Relation.ReflTransGen X.HexFaceFlip M M'

end PlaneHexGraph

end FlipConnectivity
