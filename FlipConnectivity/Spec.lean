module

public import WordRAM.Spec
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Specification: flip connectivity of perfect matchings under hexagonal face flips

This file is the authoritative statement of the definitions used by the compared result of this
repository, `Spec.DeterministicPfaffianTest` (stated in
`FlipConnectivity/Decide/Deterministic.lean`), and by `Spec.PfaffianTest`, the randomized test from
which it is derived. It imports only Mathlib and the machine model `WordRAM.Spec` (which itself
imports only Mathlib). The library has its own copies of these definitions
(`FlipConnectivity/Defs.lean` and the modules named below); `PfaffianRun.toLib` turns a
`Spec.PlaneHexGraph` into a library `PlaneHexGraph`, and the two sets of definitions agree by
unfolding.

## Hexagonal plane graphs

A drawing of a finite simple graph `G` on an orientable surface is given by a rotation system: a
permutation `rot` of the darts that fixes tails and cycles through the darts leaving each vertex.
The faces are the orbits of `faceNext rot d = rot d.symm`. A *hexagonal plane graph*
(`PlaneHexGraph`) is such a drawing in the plane (Euler's formula `|V| + |F| = |E| + 2`, `F` the
set of faces) with a designated outer face and a designated set of other faces, the *defects*,
such that every remaining face is a hexagon: six darts with six distinct tails (the field
`hexagon`; these faces are `PlaneHexGraph.hexFaces`). The graph is 2-connected, every vertex has
degree two or three, and a vertex of degree two lies on the outer face or on a defect.

A hexagonal face `H` is *alternating* in a perfect matching `M` if exactly one of any two
consecutive edges of `H` lies in `M`; flipping it (`flip M {H}`) exchanges the edges of `M` on `H`
for the others (`PlaneHexGraph.HexFaceFlip`). The graph is *flip connected*
(`PlaneHexGraph.FlipConnected`) if any perfect matching is reached from any other by finitely many
such flips.

## The randomized test

`Spec.PfaffianTest` (word RAM, Monte Carlo): five fixed word programs, each reading the output of
the previous one: an orientation program and a ray program on the encoding of the rotation system
(`rotEnc`), then per prime `p`, defect `D` and `z = ±1` three matrix programs on
`PlaneHexGraph.sigIn` (the edges and the printed orientation and ray counts), the last printing one
word (`det K_D(z) mod p`, the square of a Pfaffian); one-sided error: if the graph is flip
connected the two words agree for every prime and defect, otherwise for all defects for at most
`2 #E + 2` primes up to any bound; `O(n³ + n log p)` steps per defect, words polynomial in `n` and
`p`. `Spec.DeterministicPfaffianTest` runs it for the first `2 #E + 3` primes, found by trial
division on the machine.
-/

@[expose] public section

namespace FlipConnectivity

namespace Spec

open Finset

/-! ## Rotation systems and faces -/

section Faces

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Reversal of darts, sending `d` to `d.symm`, as a permutation of the darts of `G`. -/
def dartReverse (G : SimpleGraph V) : Equiv.Perm G.Dart :=
  Function.Involutive.toPerm _ SimpleGraph.Dart.symm_involutive

/-- The face permutation of a rotation `rot`: `faceNext rot d = rot d.symm`. -/
def faceNext (rot : Equiv.Perm G.Dart) : Equiv.Perm G.Dart :=
  (dartReverse G).trans rot

/-- The face through the dart `d`: the orbit of `d` under `faceNext rot` (membership decided
classically). -/
noncomputable def faceOf (rot : Equiv.Perm G.Dart) (d : G.Dart) : Finset G.Dart :=
  @Finset.filter G.Dart (fun d' => (faceNext rot).SameCycle d d')
    (fun d' => Classical.propDecidable ((faceNext rot).SameCycle d d')) univ

/-- The set of faces of the drawing given by `rot`. -/
noncomputable def faces (rot : Equiv.Perm G.Dart) : Finset (Finset G.Dart) :=
  univ.image (faceOf rot)

/-- The edge joining `u` and `v` lies on the boundary of a face of the set `S`. -/
def OnBoundary (S : Finset (Finset G.Dart)) (u v : V) : Prop :=
  ∃ H ∈ S, ∃ d ∈ H, (d.fst = u ∧ d.snd = v) ∨ (d.fst = v ∧ d.snd = u)

/-- The *flip* of `N` along `S`: the edges of `G` on the boundary of a face of `S` are in it
exactly when they are not in `N`, and all other edges are as in `N`. -/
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

/-- `G` is 2-connected: it has at least three vertices, it is connected, and it stays connected
after the removal of any single vertex. -/
def TwoConnected (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, (G.induce {w : V | w ≠ v}).Connected

/-- A *hexagonal plane graph*: a drawing of `G` in the plane, given by a rotation system, with a
designated outer face and a designated set of other faces, the defects, such that every other face
is a hexagon (six darts with six distinct tails). -/
structure PlaneHexGraph (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- The rotation: the next dart around the common tail. -/
  rot : Equiv.Perm G.Dart
  /-- `rot` preserves the tail of a dart. -/
  rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- The darts leaving a vertex form one cycle of `rot`. -/
  rot_sameCycle : ∀ d d' : G.Dart, d.fst = d'.fst → rot.SameCycle d d'
  /-- Euler's formula: the drawing is in the plane. -/
  euler : Fintype.card V + (faces rot).card = G.edgeFinset.card + 2
  /-- The outer face. -/
  outer : Finset G.Dart
  outer_mem : outer ∈ faces rot
  /-- The defects. -/
  defects : Finset (Finset G.Dart)
  defects_subset : defects ⊆ (faces rot).erase outer
  /-- Every face other than the outer face and the defects is a hexagon: six darts with six
  distinct tails. -/
  hexagon : ∀ H ∈ (faces rot).erase outer \ defects,
    H.card = 6 ∧ (H.image (fun d : G.Dart => d.fst)).card = 6
  /-- `G` is 2-connected. -/
  twoConnected : TwoConnected G
  /-- Every vertex has degree two or three. -/
  degree_two_or_three : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3
  /-- A vertex of degree two lies on the outer face or on a defect. -/
  degree_two : ∀ v : V, G.degree v = 2 →
    v ∈ outer.image (fun d : G.Dart => d.fst) ∨
      ∃ D ∈ defects, v ∈ D.image (fun d : G.Dart => d.fst)

namespace PlaneHexGraph

variable (X : PlaneHexGraph G)

/-- The hexagonal faces: the faces other than the outer face and the defects. -/
noncomputable def hexFaces : Finset (Finset G.Dart) := (faces X.rot).erase X.outer \ X.defects

/-- The successor of a dart along the boundary of its face. -/
def next : Equiv.Perm G.Dart := faceNext X.rot

/-- The face `H` is alternating in `M`: for every boundary dart `d` of `H`, exactly one of the edge
of `d` and the next edge along the boundary is in `M`. -/
def IsAlternating (M : G.Subgraph) (H : Finset G.Dart) : Prop :=
  ∀ d ∈ H, (M.Adj d.fst d.snd ↔ ¬ M.Adj (X.next d).fst (X.next d).snd)

/-- **One hexagonal face flip**: flip a hexagonal face that alternates in `M`. -/
def HexFaceFlip (M M' : G.Subgraph) : Prop :=
  ∃ H ∈ X.hexFaces, X.IsAlternating M H ∧ M' = flip M {H}

/-- **Flip connectivity**: every perfect matching is reached from every other by hexagonal face
flips. -/
def FlipConnected : Prop :=
  ∀ M M' : G.Subgraph, M.IsPerfectMatching → M'.IsPerfectMatching →
    Relation.ReflTransGen X.HexFaceFlip M M'

end PlaneHexGraph

end Faces

/-! ## The encoding of the rotation system

The faces as a type (`Face`: the cycles of `faceNext rot`), and the input of the orientation
program: for faces numbered by `eF`, darts numbered by `eD` and a root face `f₀`, the list of
`4 + F + 3 S` words `[F, S, r, off 0, …, off F, tg 0, rv 0, ini 0, tg 1, rv 1, ini 1, …]`: `r` is
the number of `f₀`; the darts are listed face by face, ordered by the key `(face number, eD x)`,
in slots `0, …, S - 1` (`pos`); the darts of the face numbered `u` occupy the slots
`off u ≤ i < off (u + 1)`; and for the dart `x` in slot `i`, `tg i` is the number of the face of
`x.symm`, `rv i` the slot of `x.symm`, and `ini i` an initial orientation bit (`1` iff
`eD x < eD x.symm`). -/

section RotEnc

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The faces of the drawing given by `rot`, as a type: the cycles of `faceNext rot`. -/
def Face (rot : Equiv.Perm G.Dart) : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid (faceNext rot))

/-- The face of a dart, as an element of `Face rot`. -/
def face (rot : Equiv.Perm G.Dart) (d : G.Dart) : Face rot := Quotient.mk _ d

instance (rot : Equiv.Perm G.Dart) : DecidableEq (Face rot) :=
  @Quotient.decidableEq _ _ (Equiv.Perm.instDecidableRelSameCycle (faceNext rot))

instance (rot : Equiv.Perm G.Dart) : Fintype (Face rot) :=
  @Quotient.fintype _ _ _ (Equiv.Perm.instDecidableRelSameCycle (faceNext rot))

/-- The list of the first `n` values of `w`. -/
def ofFun (n : ℕ) (w : ℕ → ℕ) : List ℕ := List.ofFn fun j : Fin n => w j

/-- The word `j` of the encoding of `(F, S, r, off, tg, rv, ini)`. -/
def encWord (F S r : ℕ) (ofs tgt rev bit : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then F else if j = 1 then S else if j = 2 then r else if j < 4 + F then ofs (j - 3)
  else if (j - (4 + F)) % 3 = 0 then tgt ((j - (4 + F)) / 3)
  else if (j - (4 + F)) % 3 = 1 then rev ((j - (4 + F)) / 3) else bit ((j - (4 + F)) / 3)

/-- The words `[F, S, r, off 0, …, off F, tg 0, rv 0, ini 0, …]`. -/
def enc (F S r : ℕ) (ofs tgt rev bit : ℕ → ℕ) : List ℕ :=
  ofFun (4 + F + 3 * S) (encWord F S r ofs tgt rev bit)

variable (rot : Equiv.Perm G.Dart) (eF : Face rot ≃ Fin (Fintype.card (Face rot)))
  (eD : G.Dart ≃ Fin (Fintype.card G.Dart))

/-- The number of the face of a dart. -/
def fi (x : G.Dart) : ℕ := eF (face rot x)

/-- The sort key of a dart: face number first. -/
def key (x : G.Dart) : ℕ := fi rot eF x * Fintype.card G.Dart + eD x

/-- The slot of a dart: its rank by the key. -/
def pos (x : G.Dart) : ℕ := #{y | key rot eF eD y < key rot eF eD x}

/-- The first slot of the face numbered `u`. -/
def ofs (u : ℕ) : ℕ := #{y : G.Dart | fi rot eF y < u}

/-- The dart in slot `i` (there is exactly one if `i < Fintype.card G.Dart`). -/
noncomputable def dartAt (i : ℕ) (h : i < Fintype.card G.Dart) : G.Dart :=
  @Classical.epsilon G.Dart ⟨eD.symm ⟨i, h⟩⟩ fun x => pos rot eF eD x = i

/-- The initial orientation: from the dart with the smaller number. -/
def ini0 (x : G.Dart) : Bool := decide ((eD x : ℕ) < eD x.symm)

/-- **The input encoding the rotation system `rot`**, with root face `f₀`. -/
noncomputable def rotEnc (f₀ : Face rot) : List ℕ :=
  enc (Fintype.card (Face rot)) (Fintype.card G.Dart) (eF f₀) (ofs rot eF)
    (fun i => if h : i < Fintype.card G.Dart then
      fi rot eF (dartAt rot eF eD i h).symm else 0)
    (fun i => if h : i < Fintype.card G.Dart then
      pos rot eF eD (dartAt rot eF eD i h).symm else 0)
    (fun i => if h : i < Fintype.card G.Dart then
      (if ini0 eD (dartAt rot eF eD i h) then 1 else 0) else 0)

namespace PlaneHexGraph

variable (X : PlaneHexGraph G)

/-- A dart of a face. -/
noncomputable def dartOf {F : Finset G.Dart} (hF : F ∈ faces X.rot) : G.Dart :=
  (show ∃ a, faceOf X.rot a = F from
    (Finset.mem_image.1 hF).elim fun a ha => ⟨a, ha.2⟩).choose

/-- The outer face, as an element of `Face X.rot`. -/
noncomputable def outerFace : Face X.rot := face X.rot (X.dartOf X.outer_mem)

/-- A defect, as an element of `Face X.rot`. -/
noncomputable def defectFace {D : Finset G.Dart} (hD : D ∈ X.defects) : Face X.rot :=
  face X.rot (X.dartOf (mem_erase.1 (X.defects_subset hD)).2)

end PlaneHexGraph

end RotEnc

/-! ## The input of the matrix program

The edges are listed once each, as the dart from the smaller to the larger vertex (`edList`). The
input of the first matrix program is `[n, p, m, S]`, then for each edge its two vertices and the
slots of its two darts, then a bit per dart slot (the printed orientation) and a count per dart
slot (the printed ray counts, or zeros). -/

section Edges

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- The edges, each as its dart from the smaller to the larger vertex. -/
noncomputable def edList : List G.Dart := (univ.filter fun x : G.Dart => x.fst < x.snd).toList

namespace PlaneHexGraph

variable (X : PlaneHexGraph G) (eF : Face X.rot ≃ Fin (Fintype.card (Face X.rot)))
  (eD : G.Dart ≃ Fin (Fintype.card G.Dart)) (eV : V ≃ Fin (Fintype.card V))

/-- Word `r` of the entry of edge `k`: its vertices and the slots of its two darts. -/
noncomputable def entryW (k r : ℕ) : ℕ :=
  if hk : k < (edList G).length then
    (if r = 0 then eV (edList G)[k].fst else if r = 1 then eV (edList G)[k].snd
      else if r = 2 then pos X.rot eF eD (edList G)[k]
      else pos X.rot eF eD (edList G)[k].symm)
  else 0

/-- Word `j` of the input of the first matrix program. -/
noncomputable def sigW (p : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then Fintype.card V else if j = 1 then p else if j = 2 then (edList G).length
  else if j = 3 then Fintype.card G.Dart
  else if j < 4 + 4 * (edList G).length then X.entryW eF eD eV ((j - 4) / 4) ((j - 4) % 4)
  else if j < 4 + 4 * (edList G).length + Fintype.card G.Dart then
    a (j - 4 - 4 * (edList G).length)
  else b (j - 4 - 4 * (edList G).length - Fintype.card G.Dart)

/-- **The input of the first matrix program**: `[n, p, m, S]`, the `m` edge entries, the bits `a`
and the counts `b`, one per dart slot. -/
noncomputable def sigIn (p : ℕ) (a b : ℕ → ℕ) : List ℕ :=
  ofFun (4 + 4 * (edList G).length + 2 * Fintype.card G.Dart) (X.sigW eF eD eV p a b)

end PlaneHexGraph

end Edges

/-- The input of a list of words (the random tape unused). -/
def inp (d : List ℕ) : WordRAM.Input := ⟨d, fun _ => 0⟩

/-! ## The Pfaffian test -/

/-- **The Pfaffian test on the word RAM (Monte Carlo), any hexagonal plane graph.** Five fixed word
programs (no real instruction, `WordRAM.Program.IsWord`), each reading the output of the previous
one. For any numbering `eF` of the faces, `eD` of the darts and `eV` of the vertices:

1. `orient` on the encoding of the rotation system (root: the outer face) prints a list `a` (an
   orientation, one bit per dart slot);
2. for each defect `D`, `ray` on the encoding followed by the number of `D` prints a list `r D`
   (the counts per dart slot of a ray from `D` to the outer face);
3. for each prime `p`, defect `D` and `z = ±1`, `signs` on `X.sigIn eF eD eV p a' b'` (the
   edges, the bits `a' t = a[t]`, and the counts `b' t = (r D)[t]` for `z = -1` or zeros for
   `z = 1`) prints a list `s`; `build` on `s` prints a list `b`; `detMod` on `b` prints one word
   `val p D z`.

The words compared are the determinants `det K_D(1)` and `det K_D(-1)` modulo `p` of the signed
adjacency matrices of the Kasteleyn orientation with the edges crossed by the ray weighted by `z`,
that is the squares of the two Pfaffians (the program computes `det K_D(z) mod p` by Gaussian
elimination). The test is one-sided: if the hexagonal plane graph is flip connected,
`val p D 1 = val p D (-1)` for every prime `p` and every defect; if not, at most `2 #E + 2` of the
primes up to any bound `N` pass for all defects. With `n` vertices, `orient` takes at most
`225 n + 99` steps and `ray` `189 n + 86` (words at most `27 n + 16`); `signs`, `build` and `detMod`
take at most `84 n + 18`, `9 n² + 66 n + 21` and `11 n³ + 37 n² + 12 n ⌊log₂ p⌋ + 62 n + 17` steps
(words at most `n² + p² + p + 45 n + 24`): per defect, the ray and the two chains take at most
`22 n³ + 92 n² + 24 n ⌊log₂ p⌋ + 613 n + 198` steps, `O(n³ + n log p)`. -/
def PfaffianTest : Prop :=
  ∃ orient ray signs build detMod : WordRAM.Program,
    (WordRAM.Program.IsWord orient ∧ WordRAM.Program.IsWord ray ∧ WordRAM.Program.IsWord signs ∧
      WordRAM.Program.IsWord build ∧ WordRAM.Program.IsWord detMod) ∧
    ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (X : PlaneHexGraph G) (eF : Face X.rot ≃ Fin (Fintype.card (Face X.rot)))
      (eD : G.Dart ≃ Fin (Fintype.card G.Dart)) (eV : V ≃ Fin (Fintype.card V)),
      ∃ (a : List ℕ) (r : Finset G.Dart → List ℕ) (val : ℕ → Finset G.Dart → ℤ → ℕ),
        WordRAM.RunsWithin orient (inp (rotEnc X.rot eF eD X.outerFace))
          (27 * Fintype.card V + 16) (225 * Fintype.card V + 99) a ∧
        (∀ D (hD : D ∈ X.defects),
          WordRAM.RunsWithin ray
            (inp (rotEnc X.rot eF eD X.outerFace ++ [(eF (X.defectFace hD) : ℕ)]))
            (27 * Fintype.card V + 16) (189 * Fintype.card V + 86) (r D)) ∧
        (∀ p : ℕ, p.Prime → ∀ D ∈ X.defects, ∀ z : ℤ, (z = 1 ∨ z = -1) →
          ∃ s b : List ℕ,
            WordRAM.RunsWithin signs
              (inp (X.sigIn eF eD eV p (fun t => a.getD t 0)
                (fun t => if z = -1 then (r D).getD t 0 else 0)))
              (Fintype.card V * Fintype.card V + p * p + p + 45 * Fintype.card V + 24)
              (84 * Fintype.card V + 18) s ∧
            WordRAM.RunsWithin build (inp s)
              (Fintype.card V * Fintype.card V + p * p + p + 45 * Fintype.card V + 24)
              (9 * (Fintype.card V * Fintype.card V) + 66 * Fintype.card V + 21) b ∧
            WordRAM.RunsWithin detMod (inp b)
              (Fintype.card V * Fintype.card V + p * p + p + 45 * Fintype.card V + 24)
              (11 * Fintype.card V ^ 3 + 37 * Fintype.card V ^ 2 +
                12 * Fintype.card V * Nat.log 2 p + 62 * Fintype.card V + 17) [val p D z]) ∧
        (X.FlipConnected → ∀ p : ℕ, p.Prime → ∀ D ∈ X.defects, val p D 1 = val p D (-1)) ∧
        (¬ X.FlipConnected → ∀ N : ℕ,
          ((Nat.primesLE N).filter fun p => ∀ D ∈ X.defects, val p D 1 = val p D (-1)).card ≤
            2 * G.edgeFinset.card + 2)

end Spec

end FlipConnectivity

end
