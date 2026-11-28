module

public import Mathlib.Basic.Real.Basic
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
# Challenge: deciding flip connectivity under hexagonal face flips exactly, by Pfaffians

This file is the statement a mathematical reader should audit. A hexagonal plane graph
(`Spec.PlaneHexGraph`) is a finite, simple, 2-connected plane graph, given by a rotation system,
whose vertices have degree 2 or 3, with a designated outer face and a designated set of other
faces, the defects, such that every remaining face is a hexagon (six darts with six distinct
tails; these are `PlaneHexGraph.hexFaces`). A hexagonal face flip exchanges the matched and
unmatched edges around a hexagonal face that alternates in a perfect matching, and the graph is
flip connected if every perfect matching is reached from every other by such flips. It states:

* `FlipConnectivity.deterministic_pfaffian_test`: there are six fixed word programs for the word
  RAM `WordRAM` (no real instruction, `WordRAM.Program.IsWord`, so every run uses only natural
  words), with step and word bounds stated for every run. `isPrime` prints `1` or `0` according
  as its input is prime. For every hexagonal plane graph with `n` vertices and edge set `E`,
  `orient` runs on an encoding of the rotation system and prints some list `a`; `ray` runs on that
  encoding and the number of a defect `D` and prints some list `r D`; and for every prime `p`,
  defect `D` and `z = 1, -1`, the chain `signs`, `build`, `detMod` runs on an input built from the
  graph, `p`, `a` and (for `z = -1`) `r D`, each program reading what the previous one printed,
  and prints one word. The first `2|E| + 3` primes are at most `16 (2|E| + 3)²`, and the graph is flip
  connected **exactly when**, for each of these primes, the words printed for `z = 1` and `z = -1`
  agree for every defect: the decision is exact. The statement does
  not say what the printed words are. In the proofs, `a` is an orientation of the edges (one bit
  per dart), `r D` describes a ray from `D` to the outer face, and the word is `det K(z) mod p` for
  the signed adjacency matrix `K(z)` of that orientation with the edges crossed by the ray
  weighted by `z`. The step bounds are `O(n)` for `orient` and `ray`, `O(n^3 + n log p)` for the
  chain and `O(sqrt q)` for `isPrime` on the input `q`.

The authoritative sources of every definition below are `WordRAM/Spec.lean` (the machine),
`FlipConnectivity/Spec.lean` (the hexagonal plane graphs, the encodings and the runs) and
`FlipConnectivity/Decide/Deterministic.lean` (the target proposition), which the proofs import.
This file copies the declarations of the first two that the target uses, in their order, then the
target proposition, then the target theorem with `sorry`. The comparator checks that every
constant used by the statement is the same kernel constant (type and value) in the solution's
environment.
-/

@[expose] public section

namespace WordRAM

/-- The input of a run: a list of words and a random tape. -/
structure Input where
  /-- The input words. -/
  data : List ℕ
  /-- The random tape. -/
  tape : ℕ → ℕ

/-- The instruction set. `r`, `a`, `b` name registers; `k` is a literal natural; `z` a literal
integer; `l` a literal instruction address. -/
inductive Instr : Type
  /-- Stop; the run has succeeded. -/
  | halt
  /-- `nreg r := n`, the number of input words. -/
  | inputSize (r : ℕ)
  /-- `nreg r := k`. -/
  | constN (r k : ℕ)
  /-- `nreg r := nreg a`. -/
  | copyN (r a : ℕ)
  /-- `nreg r := nreg a + nreg b`. -/
  | addN (r a b : ℕ)
  /-- `nreg r := nreg a - nreg b` (truncated at zero). -/
  | subN (r a b : ℕ)
  /-- `nreg r := nreg a * nreg b`. -/
  | mulN (r a b : ℕ)
  /-- `nreg r := nreg a / nreg b` (`0` if `nreg b = 0`). -/
  | divN (r a b : ℕ)
  /-- `nreg r := nreg a % nreg b` (`nreg a` if `nreg b = 0`). -/
  | modN (r a b : ℕ)
  /-- `nreg r := nmem (nreg a)`. -/
  | loadN (r a : ℕ)
  /-- `nmem (nreg a) := nreg r`. -/
  | storeN (a r : ℕ)
  /-- `rreg r := z`. -/
  | constR (r : ℕ) (z : ℤ)
  /-- `rreg r := rreg a`. -/
  | copyR (r a : ℕ)
  /-- `rreg r := rreg a + rreg b`. -/
  | addR (r a b : ℕ)
  /-- `rreg r := rreg a - rreg b`. -/
  | subR (r a b : ℕ)
  /-- `rreg r := rreg a * rreg b`. -/
  | mulR (r a b : ℕ)
  /-- `rreg r := rreg a / rreg b`; faults if `rreg b = 0`. -/
  | divR (r a b : ℕ)
  /-- `rreg r := rmem (nreg a)`. -/
  | loadR (r a : ℕ)
  /-- `rmem (nreg a) := rreg r`. -/
  | storeR (a r : ℕ)
  /-- `nreg r :=` input word number `nreg a` (`0` past the end). -/
  | readIn (r a : ℕ)
  /-- `nreg r :=` word number `nreg a` of the random tape. -/
  | rand (r a : ℕ)
  /-- `pc := l`. -/
  | jump (l : ℕ)
  /-- If `nreg a < nreg b` then `pc := l` else continue. -/
  | brLtN (a b l : ℕ)
  /-- If `rreg a < rreg b` then `pc := l` else continue. -/
  | brLtR (a b l : ℕ)
  /-- Append `nreg a` to the output. -/
  | outN (a : ℕ)

/-- A program is a finite list of instructions; instruction addresses are list positions. -/
abbrev Program : Type := List Instr

/-- A real instruction: one that reads or writes a real register or a real memory cell, or
compares two real registers. -/
def Instr.isReal : Instr → Bool
  | .constR .. | .copyR .. | .addR .. | .subR .. | .mulR .. | .divR .. | .loadR .. | .storeR ..
  | .brLtR .. => true
  | _ => false

/-- A word program: it contains no real instruction, so its runs touch only the natural
registers and natural memory. -/
def Program.IsWord (prog : Program) : Prop := ∀ i ∈ prog, i.isReal = false

/-- A machine configuration. -/
structure Config where
  /-- The program counter. -/
  pc : ℕ
  /-- Natural registers. -/
  nreg : ℕ → ℕ
  /-- Real registers. -/
  rreg : ℕ → ℝ
  /-- Natural memory. -/
  nmem : ℕ → ℕ
  /-- Real memory. -/
  rmem : ℕ → ℝ
  /-- The words output so far, in order. -/
  output : List ℕ

/-- The initial configuration: program counter `0`, all registers and memory cells zero,
nothing output. -/
def initConfig : Config :=
  { pc := 0, nreg := fun _ => 0, rreg := fun _ => 0, nmem := fun _ => 0, rmem := fun _ => 0,
    output := [] }

/-- Update one entry of a register file or memory. -/
def upd {α : Type} (f : ℕ → α) (i : ℕ) (v : α) : ℕ → α :=
  fun j => if j = i then v else f j

/-- Execute one instruction of `prog` on input `P` from configuration `c`. Returns `none` on a
fault (program counter out of range, or real division by zero) or when the current instruction
is `halt`; otherwise the next configuration. -/
noncomputable def step (prog : Program) (P : Input) (c : Config) : Option Config :=
  match prog[c.pc]? with
  | none => none
  | some ins =>
    match ins with
    | .halt => none
    | .inputSize r => some { c with pc := c.pc + 1, nreg := upd c.nreg r P.data.length }
    | .constN r k => some { c with pc := c.pc + 1, nreg := upd c.nreg r k }
    | .copyN r a => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a) }
    | .addN r a b => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a + c.nreg b) }
    | .subN r a b => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a - c.nreg b) }
    | .mulN r a b => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a * c.nreg b) }
    | .divN r a b => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a / c.nreg b) }
    | .modN r a b => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nreg a % c.nreg b) }
    | .loadN r a => some { c with pc := c.pc + 1, nreg := upd c.nreg r (c.nmem (c.nreg a)) }
    | .storeN a r => some { c with pc := c.pc + 1, nmem := upd c.nmem (c.nreg a) (c.nreg r) }
    | .constR r z => some { c with pc := c.pc + 1, rreg := upd c.rreg r (z : ℝ) }
    | .copyR r a => some { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a) }
    | .addR r a b => some { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a + c.rreg b) }
    | .subR r a b => some { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a - c.rreg b) }
    | .mulR r a b => some { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a * c.rreg b) }
    | .divR r a b =>
        if c.rreg b = 0 then none
        else some { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rreg a / c.rreg b) }
    | .loadR r a => some { c with pc := c.pc + 1, rreg := upd c.rreg r (c.rmem (c.nreg a)) }
    | .storeR a r => some { c with pc := c.pc + 1, rmem := upd c.rmem (c.nreg a) (c.rreg r) }
    | .readIn r a => some { c with pc := c.pc + 1, nreg := upd c.nreg r (P.data.getD (c.nreg a) 0) }
    | .rand r a => some { c with pc := c.pc + 1, nreg := upd c.nreg r (P.tape (c.nreg a)) }
    | .jump l => some { c with pc := l }
    | .brLtN a b l => some { c with pc := if c.nreg a < c.nreg b then l else c.pc + 1 }
    | .brLtR a b l => some { c with pc := if c.rreg a < c.rreg b then l else c.pc + 1 }
    | .outN a => some { c with pc := c.pc + 1, output := c.output ++ [c.nreg a] }

/-- Run `k` instructions, faulting if any step faults. -/
noncomputable def run (prog : Program) (P : Input) : ℕ → Config → Option Config
  | 0, c => some c
  | k + 1, c => (step prog P c).bind (run prog P k)

/-- The configuration is at a `halt` instruction. -/
def AtHalt (prog : Program) (c : Config) : Prop := prog[c.pc]? = some Instr.halt

/-- Every natural register and every natural memory cell of `c` is at most `W`. -/
def WordsBounded (W : ℕ) (c : Config) : Prop :=
  (∀ r, c.nreg r ≤ W) ∧ (∀ a, c.nmem a ≤ W)

/-- `prog`, started on input `P` in the initial configuration, executes exactly `k`
instructions without faulting and then sits at `halt`, every configuration along the way
(including the final one) has its natural words bounded by `W`, and the output at the end is
`out`. The run is charged `k + 1` steps: one for each executed instruction and one for the final
`halt`. -/
def RunsWithin (prog : Program) (P : Input) (W : ℕ) (steps : ℕ) (out : List ℕ) : Prop :=
  ∃ k : ℕ, k + 1 ≤ steps ∧
    (∀ i, i ≤ k → ∃ c, run prog P i initConfig = some c ∧ WordsBounded W c) ∧
    ∃ c, run prog P k initConfig = some c ∧ AtHalt prog c ∧ c.output = out

end WordRAM

end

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

end Spec

namespace Spec

/-- **The Pfaffian test modulo the first `2|E| + 3` primes.** Six word programs (no real instruction,
`WordRAM.Program.IsWord`). `isPrime` on `[q]` prints `[1]` if `q` is prime and `[0]` otherwise,
within `8 ⌊√q⌋ + 16` steps for every word bound `W ≥ 4 q + 8`, so the machine finds the first
`2|E| + 3` primes, all at most `16 (2|E| + 3)²`, by testing `q = 0, 1, 2, …`. `orient` and `ray` run
on the encoding `rotEnc` of the rotation system, and for every prime `p`, defect and `z = 1, -1` the
chain `signs`, `build`, `detMod` runs on `sigIn` and prints one word. The hexagonal plane graph is
flip connected **exactly when**, for each of the first `2|E| + 3` primes `p`, the words printed for
`z = 1` and `z = -1` agree for every defect: the decision is exact. The statement does not say
what the words are; in the proofs they are determinants modulo `p` of signed adjacency matrices. -/
def DeterministicPfaffianTest : Prop :=
  ∃ orient ray signs build detMod isPrime : WordRAM.Program,
    (WordRAM.Program.IsWord orient ∧ WordRAM.Program.IsWord ray ∧ WordRAM.Program.IsWord signs ∧
      WordRAM.Program.IsWord build ∧ WordRAM.Program.IsWord detMod ∧
      WordRAM.Program.IsWord isPrime) ∧
    (∀ q W : ℕ, 4 * q + 8 ≤ W →
      WordRAM.RunsWithin isPrime (inp [q]) W (8 * Nat.sqrt q + 16) [if q.Prime then 1 else 0]) ∧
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
        (∀ i ≤ 2 * G.edgeFinset.card + 2,
          Nat.nth Nat.Prime i ≤ 16 * (2 * G.edgeFinset.card + 3) ^ 2) ∧
        (X.FlipConnected ↔ ∀ i ≤ 2 * G.edgeFinset.card + 2, ∀ D ∈ X.defects,
          val (Nat.nth Nat.Prime i) D 1 = val (Nat.nth Nat.Prime i) D (-1))

end Spec

end FlipConnectivity

end

/-! ## The target -/

public section

namespace FlipConnectivity

/-- **The Pfaffian test modulo the first `2|E| + 3` primes.** -/
theorem deterministic_pfaffian_test : Spec.DeterministicPfaffianTest := by
  sorry

end FlipConnectivity

end
