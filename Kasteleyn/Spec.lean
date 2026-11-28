module

public import WordRAM.Spec
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Specification: Kasteleyn orientations, the Pfaffian method, and a linear-time orientation

The basic definitions of the `Kasteleyn` library: rotation systems and their faces, Kasteleyn
orientations, Pfaffians and the signed adjacency matrix, and the encoding of a rotation system as
an input of the machine. It imports only Mathlib and the machine model `WordRAM.Spec` (which
itself imports only Mathlib).

## Contents

* Rotation systems (`RotationSystem`), the face permutation (`RotationSystem.faceNext`), faces
  (`RotationSystem.Face`, `RotationSystem.face`) and plane rotation systems
  (`RotationSystem.IsPlane`: connected, with Euler's formula `|V| + |F| = |E| + 2`).
* Orientations (`IsOrientation`), clockwise edges of a face (`RotationSystem.cwCount`) and
  Kasteleyn orientations (`RotationSystem.IsKasteleyn`).
* The Pfaffian (`pf`, by expansion along the first row), perfect matchings
  (`perfectMatchingsOn`, `graphPerfectMatchings`) and the signed weighted adjacency matrix of an
  orientation (`signedAdj`).
* The encoding of a rotation system as an input of the machine (`Orient.rotEnc`), the slot of a
  dart in it (`Orient.pos`) and the word bound (`Orient.rotW`).

## Conventions

* A graph is a Mathlib `SimpleGraph` on a finite vertex type; a dart (`G.Dart`) is an edge with
  a direction. A rotation system lists the darts leaving each vertex in one cycle; the faces are
  the cycles of `d ↦ rot d.symm`. A rotation system of a connected graph is the combinatorial
  form of an embedding in an oriented closed surface, and the surface is the sphere exactly when
  Euler's formula holds (Edmonds; Mohar and Thomassen, *Graphs on Surfaces*, §3.2 and §4.1);
  that correspondence is classical and not formalized here.
* An orientation is a function `o : G.Dart → Bool` with `o d.symm = !o d`; the edge of `d` is
  oriented from `d.fst` to `d.snd` when `o d = true`.
* A perfect matching is a fixed-point-free involution `μ` of the vertices with `G.Adj x (μ x)`
  for every `x`; each matched pair is listed once, as `x < μ x`.
* The machine is `WordRAM`: natural and real registers and memory, unit cost per executed
  instruction and one step for the final `halt`, and a bound on every natural word along the run
  (`WordRAM.RunsWithin`).
-/

@[expose] public section

namespace Kasteleyn

open Finset SimpleGraph

/-! ### Rotation systems and faces -/

section Map

variable {V : Type*} {G : SimpleGraph V}

/-- A rotation system on a simple graph `G`: a permutation `rot` of the darts of `G` which,
for every vertex `v`, permutes the darts leaving `v` in a single cycle. -/
structure RotationSystem (G : SimpleGraph V) where
  /-- The successor of a dart in the cyclic order of the darts leaving its initial vertex. -/
  rot : Equiv.Perm G.Dart
  fst_rot : ∀ d, (rot d).fst = d.fst
  sameCycle_of_fst_eq : ∀ d d' : G.Dart, d.fst = d'.fst → rot.SameCycle d d'

/-- The reversal of darts as a permutation. -/
def dartRev (G : SimpleGraph V) : Equiv.Perm G.Dart :=
  Function.Involutive.toPerm _ Dart.symm_involutive

namespace RotationSystem

variable (M : RotationSystem G)

/-- The face permutation: the boundary walk of a face continues a dart `d` by the successor of
`d.symm` in the rotation at the head of `d`. -/
def faceNext : Equiv.Perm G.Dart := (dartRev G).trans M.rot

/-- The faces: the cycles of the face permutation. -/
def Face : Type _ := Quotient (Equiv.Perm.SameCycle.setoid M.faceNext)

/-- The face of a dart: the face whose boundary walk traverses the dart. -/
def face (d : G.Dart) : M.Face := Quotient.mk _ d

section Fintype

variable [Fintype V] [DecidableRel G.Adj]

variable [DecidableEq V]

instance : DecidableEq M.Face :=
  @Quotient.decidableEq _ _ (Equiv.Perm.instDecidableRelSameCycle M.faceNext)

instance : Fintype M.Face :=
  @Quotient.fintype _ _ _ (Equiv.Perm.instDecidableRelSameCycle M.faceNext)

/-- A rotation system is *plane* (of genus zero) if the graph is connected and Euler's formula
`|V| + |F| = |E| + 2` holds, `F` the set of faces.

Faces are the cycles of the face permutation on the darts, so a graph without edges has no
faces here. A connected graph without edges is a single vertex; it is not plane in this sense
(`1 + 0 ≠ 0 + 2`), so statements assuming `IsPlane` leave it out. -/
structure IsPlane : Prop where
  connected : G.Connected
  euler : Fintype.card V + Fintype.card M.Face = #G.edgeFinset + 2

end Fintype

end RotationSystem

end Map

/-! ### Kasteleyn orientations -/

section Orientation

variable {V : Type*} {G : SimpleGraph V}

/-- `o` is an orientation of `G`: of the two darts of every edge, exactly one is selected. -/
def IsOrientation (o : G.Dart → Bool) : Prop := ∀ d, o d.symm = !o d

namespace RotationSystem

variable (M : RotationSystem G) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The number of edges on the boundary walk of the face `f` which are clockwise in `f`, i.e.
oriented by `o` as the dart of `f` traversing them. -/
def cwCount (o : G.Dart → Bool) (f : M.Face) : ℕ := #{d | M.face d = f ∧ o d = true}

/-- A *Kasteleyn orientation* with respect to the outer face `f₀`: every face other than `f₀`
has an odd number of clockwise edges. -/
def IsKasteleyn (o : G.Dart → Bool) (f₀ : M.Face) : Prop :=
  IsOrientation o ∧ ∀ f ≠ f₀, Odd (M.cwCount o f)

end RotationSystem

end Orientation

/-! ### The Pfaffian -/

section Pfaffian

variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

/-- The rank of `x` in `s`: the number of elements of `s` strictly smaller than `x`. -/
def rankIn (s : Finset ι) (x : ι) : ℕ := #(s.filter (· < x))

/-- Auxiliary recursion for `pfOn`, with the cardinality as fuel. -/
def pfAux (A : Matrix ι ι R) : ℕ → Finset ι → R
  | 0, _ => 1
  | 1, _ => 0
  | n + 2, s =>
    if h : s.Nonempty then
      ∑ b ∈ s.erase (s.min' h),
        (-1) ^ (rankIn s b + 1) * A (s.min' h) b * pfAux A n ((s.erase (s.min' h)).erase b)
    else 0

/-- The Pfaffian of the principal submatrix of `A` with rows and columns in `s`: if `m` is the
least element of `s`, then
`pfOn A s = ∑ b ∈ s \ {m}, (-1) ^ (rankIn s b + 1) * A m b * pfOn A (s \ {m, b})`, and
`pfOn A ∅ = 1`. -/
def pfOn (A : Matrix ι ι R) (s : Finset ι) : R := pfAux A #s s

/-- The Pfaffian of a square matrix indexed by a finite linear order. -/
def pf [Fintype ι] (A : Matrix ι ι R) : R := pfOn A univ

end Pfaffian

/-! ### Perfect matchings and the signed adjacency matrix -/

section Matching

open Equiv

variable {ι : Type*}

/-- `μ` is a perfect matching of `s`: an involution of `ι` whose fixed points are exactly the
elements outside `s`. -/
def IsPerfectMatchingOn (s : Finset ι) (μ : Perm ι) : Prop :=
  (∀ x, μ (μ x) = x) ∧ ∀ x, μ x = x ↔ x ∉ s

variable [LinearOrder ι]

instance (s : Finset ι) [Fintype ι] : DecidablePred (IsPerfectMatchingOn s) := fun μ =>
  (inferInstance : Decidable ((∀ x, μ (μ x) = x) ∧ ∀ x, μ x = x ↔ x ∉ s))

/-- The finite set of perfect matchings of `s`. -/
def perfectMatchingsOn [Fintype ι] (s : Finset ι) : Finset (Perm ι) :=
  univ.filter (IsPerfectMatchingOn s)

end Matching

section SignedAdj

open Equiv

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {R : Type*}
  [CommRing R]

/-- The signed weighted adjacency matrix of an orientation `o` with edge weights `w`: the entry at
`(x, y)` is `w {x, y}` if the edge is oriented from `x` to `y`, `-w {x, y}` if it is oriented from
`y` to `x`, and `0` if `x` and `y` are not adjacent. -/
def signedAdj (o : G.Dart → Bool) (w : Sym2 V → R) : Matrix V V R := fun x y =>
  if h : G.Adj x y then (if o ⟨(x, y), h⟩ then w s(x, y) else -w s(x, y)) else 0

variable [Fintype V]

/-- The perfect matchings of `G`: the fixed-point-free involutions of the vertices which match
every vertex with a neighbour. -/
def graphPerfectMatchings (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Perm V) :=
  (perfectMatchingsOn (univ : Finset V)).filter fun μ => ∀ x, G.Adj x (μ x)

end SignedAdj

/-! ### The machine encoding of a rotation system

The input of the orientation program for a rotation system `M` with `F` faces and `S` darts,
faces numbered by `eF`, darts numbered by `eD` and root face `f₀`, is the list of `4 + F + 3 S`
words `[F, S, r, off 0, …, off F, tg 0, rv 0, ini 0, tg 1, rv 1, ini 1, …]`: `r` is the index of
`f₀`; the darts are listed face by face, ordered by the key `(face index, eD x)`, in slots
`0, …, S - 1`; the darts of the face with index `u` occupy the slots `off u ≤ i < off (u + 1)`;
and for the dart `x` in slot `i`, `tg i` is the index of the face of `x.symm`, `rv i` the slot of
`x.symm`, and `ini i` an initial orientation bit (`1` iff `eD x < eD x.symm`). -/

namespace Orient

/-- The input of a run on the words `d`; the random tape is not used. -/
def inp (d : List ℕ) : WordRAM.Input := ⟨d, fun _ => 0⟩

/-- The list of the first `n` values of `w`. -/
def ofFun (n : ℕ) (w : ℕ → ℕ) : List ℕ := List.ofFn fun j : Fin n => w j

/-- The word `j` of the encoding of `(F, S, r, off, tg, rv, ini)`. -/
def encWord (F S r : ℕ) (ofs tgt rev bit : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then F else if j = 1 then S else if j = 2 then r else if j < 4 + F then ofs (j - 3)
  else if (j - (4 + F)) % 3 = 0 then tgt ((j - (4 + F)) / 3)
  else if (j - (4 + F)) % 3 = 1 then rev ((j - (4 + F)) / 3) else bit ((j - (4 + F)) / 3)

/-- The input `[F, S, r, off 0, …, off F, tg 0, rv 0, ini 0, …]`. -/
def enc (F S r : ℕ) (ofs tgt rev bit : ℕ → ℕ) : List ℕ :=
  ofFun (4 + F + 3 * S) (encWord F S r ofs tgt rev bit)

section rot

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (M : RotationSystem G) (eF : M.Face ≃ Fin (Fintype.card M.Face))
  (eD : G.Dart ≃ Fin (Fintype.card G.Dart))

/-- The index of the face of a dart. -/
def fi (x : G.Dart) : ℕ := eF (M.face x)

/-- The sort key of a dart: face index first. -/
def key (x : G.Dart) : ℕ := fi M eF x * Fintype.card G.Dart + eD x

/-- The slot of a dart: its rank by the key. -/
def pos (x : G.Dart) : ℕ := #{y | key M eF eD y < key M eF eD x}

/-- The first slot of the face with index `u`. -/
def ofs (u : ℕ) : ℕ := #{y : G.Dart | fi M eF y < u}

variable {M eF eD}

/-- The dart in slot `i`: a dart whose slot is `i` (there is exactly one if
`i < Fintype.card G.Dart`). -/
noncomputable def dartAt (i : ℕ) (h : i < Fintype.card G.Dart) : G.Dart :=
  @Classical.epsilon G.Dart ⟨eD.symm ⟨i, h⟩⟩ fun x => pos M eF eD x = i

variable (M eF eD)

/-- The initial orientation: from the dart with the smaller index. -/
def ini0 (x : G.Dart) : Bool := decide ((eD x : ℕ) < eD x.symm)

/-- **The input encoding a rotation system**, with root face `f₀`. -/
noncomputable def rotEnc (f₀ : M.Face) : List ℕ :=
  enc (Fintype.card M.Face) (Fintype.card G.Dart) (eF f₀) (ofs M eF)
    (fun i => if h : i < Fintype.card G.Dart then
      fi M eF (dartAt (M := M) (eF := eF) (eD := eD) i h).symm else 0)
    (fun i => if h : i < Fintype.card G.Dart then
      pos M eF eD (dartAt (M := M) (eF := eF) (eD := eD) i h).symm else 0)
    (fun i => if h : i < Fintype.card G.Dart then
      (if ini0 eD (dartAt (M := M) (eF := eF) (eD := eD) i h) then 1 else 0) else 0)

/-- The word bound used for the encoding. -/
def rotW : ℕ := 4 * Fintype.card M.Face + 5 * Fintype.card G.Dart + 8

end rot

end Orient

end Kasteleyn

end
