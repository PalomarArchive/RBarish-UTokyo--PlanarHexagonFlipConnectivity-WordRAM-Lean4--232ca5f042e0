# Flip connectivity of perfect matchings under hexagonal face flips, decided exactly by Pfaffians modulo the first 2|E| + 3 primes, on a word RAM, in Lean 4

A Lean 4 and Mathlib formalization of an algorithm, on an explicit word RAM, that decides exactly
whether flipping alternating hexagonal faces connects all perfect matchings of a plane graph
(2-connected, every vertex of degree 2 or 3, every inner face a hexagon or a designated defect), by
comparing Pfaffians modulo each of the first `2|E| + 3` primes, which the machine finds by trial
division. All proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Author and maintainer: Robert D. Barish ([rbarish@ims.u-tokyo.ac.jp](mailto:rbarish@ims.u-tokyo.ac.jp)).

## Submission

| Challenge | Solution | Comparator configuration | Metadata | Theorems |
|---|---|---|---|---|
| `DeterministicFlipChallenge.lean` | `DeterministicFlipSolution.lean` | `comparator.json` | `formalization.yaml` | 1 |

The Challenge module is the statement to audit: it is self-contained, imports only Mathlib and ends
with the compared theorem proved by `sorry`. The Solution module imports the libraries of this
repository, never the Challenge. The configuration permits exactly the axioms `propext`,
`Quot.sound` and `Classical.choice`, compares no definitions separately (`definition_names` is
empty) and enables nanoda. The definitions in the Challenge are copies of the specification modules
`WordRAM/Spec.lean`, `FlipConnectivity/Spec.lean`, `FlipConnectivity/Decide/Deterministic.lean` (the
declarations the statements use); the comparator checks that every constant used by the compared
statements is the same kernel constant in the Solution's environment.

## Statement

### Common definitions

**The machine (`WordRAM`).** A program is a finite list of instructions, addressed by list position.
A configuration has a program counter, natural registers and natural memory cells (`ℕ → ℕ`), real
registers and real memory cells (`ℕ → ℝ`), and an output list. The instructions are: `halt`; reading
the number of input words and the input word at a register address (`0` past the end); natural
constants, copy, `+`, truncated `-`, `*`, `/` (`0` on division by zero) and `%` (`a % 0 = a`);
natural load and store at a register address; the same for reals with real division (division by
zero is a fault); reading a word of the random tape; jumps; branches on `<` for naturals and for
reals; and appending a natural register to the output. Every instruction costs one step.
`WordRAM.RunsWithin prog P W T out` says: started on input `P` from the all-zero configuration,
`prog` executes some number `k` of instructions without fault and then stands at a `halt`
instruction, `k + 1 ≤ T` (the final `halt` is charged one step), every configuration along the run
(the last one included) has all natural registers and all natural memory cells at most `W`, and the
output at the end is `out`. Real registers are not bounded, so a program using them is not a
word-RAM program: `Instr.isReal` marks the instructions that read, write or compare reals, and
`Program.IsWord prog` says that `prog` contains none of them. The statements below require it of
every program. All inputs in the statements below have the random tape constantly `0`.

### Deciding flip connectivity exactly (`DeterministicFlipChallenge.lean`)

Definitions: for a Mathlib simple graph `G` with vertex set `V` and edge set `E`, a rotation system
is a permutation `rot` of the darts that keeps the initial vertex and permutes the darts leaving
each vertex in a single cycle; the faces are the cycles of `d ↦ rot d.symm`. A face `H` *alternates*
in a subgraph `M` if, for every dart `d` of `H`, exactly one of the edge of `d` and the edge of the
next dart along `H` is in `M`; `flip M S` exchanges the edges of `M` on the boundaries of the faces
in `S`.

A *hexagonal plane graph* (`PlaneHexGraph`) is a rotation system with `|V| + |F| = |E| + 2` (`F`
the set of faces), a designated outer face and a set of other faces, the *defects*, such that every
face other than the outer face and the defects is a hexagon, with six darts and six distinct
initial vertices (these faces are `PlaneHexGraph.hexFaces`); `G` is 2-connected (`TwoConnected`),
every vertex has degree 2 or 3, and every vertex of degree 2 lies on the outer face or on a defect.
A *hexagonal face flip* (`PlaneHexGraph.HexFaceFlip`) replaces a perfect matching `M` by
`flip M {H}` for a hexagonal face `H` that alternates in `M`; the graph is *flip connected* if every
perfect matching is joined to every other by a sequence of hexagonal face flips.

The inputs are built from numberings `eF`, `eD`, `eV` of the faces, darts and vertices. `rotEnc`
encodes the rotation system with the outer face as root, as `[F, S, r, off 0, …, off F]` followed by
three words per dart slot: `r` is the index of the outer face, the darts are listed face by face,
`off u` is the first slot of face `u`, and for each dart the words are the face index and slot of
its reverse and a bit, `1` iff its number is smaller than that of its reverse. `sigIn` encodes, for
a prime `p`, the vertices, the edges and two words per dart read from the outputs of earlier runs.

* `FlipConnectivity.deterministic_pfaffian_test`: there are six word programs `orient`, `ray`,
  `signs`, `build`, `detMod`, `isPrime` such that (i) for every `q` and `W ≥ 4q + 8`, `isPrime` run
  on `[q]` halts within `8 ⌊√q⌋ + 16` steps with natural words at most `W` and prints `[1]` if `q`
  is prime and `[0]` otherwise; and (ii) for every hexagonal plane graph with `n` vertices and all
  numberings `eF`, `eD`, `eV` there are a list `a`, lists `r D` for the defects `D` and words
  `val p D z` such that: `orient` run on `rotEnc` halts within `225n + 99` steps with words at most
  `27n + 16` and prints `a`; for every defect `D`, `ray` run on `rotEnc` followed by the number of
  `D` halts within `189n + 86` steps with words at most `27n + 16` and prints `r D`; for every prime
  `p`, defect `D` and `z ∈ {1, -1}`, with `W = n² + p² + p + 45n + 24`, `signs` run on `sigIn` (from
  `p`, `a`, and `r D` if `z = -1`, zeros otherwise) halts within `84n + 18` steps, `build` run on
  what `signs` printed within `9n² + 66n + 21` steps, and `detMod` run on what `build` printed
  within `11n³ + 37n² + 12n ⌊log₂ p⌋ + 62n + 17` steps, all with words at most `W`, `detMod`
  printing `[val p D z]`; the first `2|E| + 3` primes are at most `16 (2|E| + 3)²`; and the graph is
  flip connected iff `val p D 1 = val p D (-1)` for each of the first `2|E| + 3` primes `p` and
  every defect `D`. The statement does not say what the printed words are; in the proofs, `a` is a
  Kasteleyn orientation, `r D` marks the edges crossed by a ray from `D` to the outer face, and
  `val p D z = det K(z) mod p` for the signed adjacency matrix `K(z)` with the crossed edges
  weighted by `z`. The procedure is a sequence of runs of fixed programs, the bookkeeping between
  them being described by the statement rather than compiled into one program. The library also
  proves that such a graph has at most `3n/2` edges and that the steps of all runs of the procedure
  total at most `200000 (d + 1)(n + 1)⁴` for `d` defects
  (`FlipConnectivity.deterministic_steps_le`); these are not part of the compared statement.

## Libraries

Each library root module (`WordRAM.lean`, …) imports the modules of the library present here. The
libraries contain exactly the modules needed by the Solution (59 modules).

| Library | Modules | Content |
|---|---|---|
| `WordRAM` | 7 | the machine, structured programs and their compilation, word programs |
| `Kasteleyn` | 18 | Pfaffians and perfect matchings, rotation systems, faces and Kasteleyn orientations, the orientation program, rays to the outer face |
| `NestedDissection` | 7 | determinants modulo a prime on the machine, the random-prime bound |
| `FlipConnectivity` | 27 | hexagonal plane graphs, hexagonal face flips, the Pfaffian test with crossing weights, trial division, the bound on the first primes |

`Audit.lean` prints the axioms of the compared theorem and of 26 further theorems of the libraries.

## Checking

Toolchain `leanprover/lean4:v4.35.0-rc2`; Mathlib as pinned in `lakefile.toml` and
`lake-manifest.json`.

```bash
lake exe cache get && lake build
lake env lean Audit.lean    # every report names only propext, Classical.choice, Quot.sound
lake comparator --config comparator.json --paranoid
```

`lake comparator` needs `bwrap` and the toolchain's `bin` directory on `PATH`.

## License

Apache-2.0 (`LICENSE`).
