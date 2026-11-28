module

public import FlipConnectivity.Spec
public import FlipConnectivity.Decide.ParityPipeline
public import FlipConnectivity.Flip.Basic
public import WordRAM.Machine.IsWord

/-!
# The Pfaffian test, proved from a small part of the library

`PfaffianRun.pfaffian_test : Spec.PfaffianTest`, proved importing only the modules it needs (the
parity pipeline, `PlaneHexGraph.parity_decision` and `PlaneHexGraph.flipConnected_iff_unenclosed`),
so that the test can be used without the rest of the library.
-/

@[expose] public section

namespace FlipConnectivity

namespace PfaffianRun

open WordRAM

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (X : Spec.PlaneHexGraph G)

/-- The library hexagonal plane graph with the fields of a specification one: its designated
hexagons are the hexagonal faces `X.hexFaces`, so `hexes_eq` holds by definition. -/
noncomputable def toLib (X : Spec.PlaneHexGraph G) : FlipConnectivity.PlaneHexGraph G where
  rot := X.rot
  rot_fst := X.rot_fst
  rot_sameCycle := X.rot_sameCycle
  hexes := X.hexFaces
  hexagon := X.hexagon
  euler := X.euler
  outer := X.outer
  outer_mem := X.outer_mem
  defects := X.defects
  defects_subset := X.defects_subset
  hexes_eq := rfl
  twoConnected := X.twoConnected
  degree_two_or_three := X.degree_two_or_three
  degree_two := X.degree_two

theorem toLib_flipConnected : (toLib X).FlipConnected ↔ X.FlipConnected := Iff.rfl

end

section
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (X : Spec.PlaneHexGraph G) (eF : Spec.Face X.rot ≃ Fin (Fintype.card (Spec.Face X.rot)))
  (eD : G.Dart ≃ Fin (Fintype.card G.Dart)) (eV : V ≃ Fin (Fintype.card V))

theorem toLib_rotEnc :
    Kasteleyn.Orient.rotEnc (toLib X).toRot eF eD (toLib X).outerFace =
      Spec.rotEnc X.rot eF eD X.outerFace := rfl

theorem toLib_defectFace {D : Finset G.Dart} (hD : D ∈ X.defects) :
    ((eF ((toLib X).defectFace hD) : ℕ)) = (eF (X.defectFace hD) : ℕ) := rfl

theorem toLib_sigIn (p : ℕ) (a b : ℕ → ℕ) :
    (toLib X).sigIn eF eD eV p a b = X.sigIn eF eD eV p a b := rfl

/-- `sigIn` reads its bits and counts only below the number of darts. -/
theorem sigIn_congr (p : ℕ) {a b a' b' : ℕ → ℕ} (ha : ∀ t < Fintype.card G.Dart, a t = a' t)
    (hb : ∀ t < Fintype.card G.Dart, b t = b' t) :
    X.sigIn eF eD eV p a b = X.sigIn eF eD eV p a' b' := by
  unfold Spec.PlaneHexGraph.sigIn Spec.ofFun
  congr 1
  funext j
  have hj := j.2
  unfold Spec.PlaneHexGraph.sigW
  split_ifs <;> first | rfl | (apply ha; omega) | (apply hb; omega)

end

section
open PlaneHexGraph Kasteleyn Kasteleyn.Orient Machine Machine.Stmt
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X : FlipConnectivity.PlaneHexGraph G} {eF : X.toRot.Face ≃ Fin (Fintype.card X.toRot.Face)}
  {eD : G.Dart ≃ Fin (Fintype.card G.Dart)}

/-- Flip form of `parity_decision`: the same statement with `FlipConnected` for
`Unenclosed`. -/
theorem parity_decision' {o : ℕ → ℕ} {P : Finset G.Dart → List G.Dart}
    (hK : X.toRot.IsKasteleyn (oDec X eF eD o) X.outerFace)
    (hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer) (N : ℕ) :
    (X.FlipConnected ↔ ∀ D ∈ X.defects,
      (kmatK (oDec X eF eD o) (P D) 1).det = (kmatK (oDec X eF eD o) (P D) (-1)).det) ∧
    (X.FlipConnected → ∀ p : ℕ, p.Prime → ∀ D ∈ X.defects,
      [((kmatK (oDec X eF eD o) (P D) 1).det : ZMod p).val] =
        [((kmatK (oDec X eF eD o) (P D) (-1)).det : ZMod p).val]) ∧
    (¬ X.FlipConnected → ((Nat.primesLE N).filter fun p => ∀ D ∈ X.defects,
      [((kmatK (oDec X eF eD o) (P D) 1).det : ZMod p).val] =
        [((kmatK (oDec X eF eD o) (P D) (-1)).det : ZMod p).val]).card ≤
      2 * G.edgeFinset.card + 2) := by
  rw [X.flipConnected_iff_unenclosed]; exact parity_decision (X := X) (eF := eF) (eD := eD) hK hP N

end

theorem getD_map_range (f : ℕ → ℕ) {S t : ℕ} (ht : t < S) :
    ((List.range S).map f).getD t 0 = f t := by
  simp [List.getD_eq_getElem?_getD, ht]

theorem detCost_le (d : List ℕ) {n p : ℕ} (h1 : NestedDissection.DetMod.dim d = n)
    (h2 : NestedDissection.DetMod.prm d = p) :
    NestedDissection.DetMod.detCost d + 1 ≤
      11 * n ^ 3 + 37 * n ^ 2 + 12 * n * Nat.log 2 p + 62 * n + 17 := by
  have h := Nat.mul_le_mul_left (NestedDissection.DetMod.dim d)
    (NestedDissection.DetMod.colCost_le d)
  unfold NestedDissection.DetMod.detCost
  rw [h1, h2] at h
  rw [h1]
  have e : n * (11 * n * n + 30 * n + 12 * Nat.log 2 p + 62) =
      11 * n ^ 3 + 30 * n ^ 2 + 12 * n * Nat.log 2 p + 62 * n := by ring
  have e2 : 7 * n * n = 7 * n ^ 2 := by ring
  omega

open Kasteleyn Kasteleyn.Orient Machine Machine.Stmt in
/-- **The Pfaffian test on the word RAM (Monte Carlo)** (`Spec.PfaffianTest`), from the
library theorems `PlaneHexGraph.parity_pipeline` and `PlaneHexGraph.parity_decision`. -/
theorem pfaffian_test : Spec.PfaffianTest := by
  refine ⟨compile Orient.orient 0 ++ [Instr.halt], compile Orient.ray 0 ++ [Instr.halt],
    compile NestedDissection.DetMod.signs 0 ++ [Instr.halt],
    compile NestedDissection.DetMod.build 0 ++ [Instr.halt],
    compile NestedDissection.DetMod.detMod 0 ++ [Instr.halt],
    ⟨Stmt.isWord_compile_halt (by kernel_rfl), Stmt.isWord_compile_halt (by kernel_rfl),
      Stmt.isWord_compile_halt (by kernel_rfl), Stmt.isWord_compile_halt (by kernel_rfl),
      Stmt.isWord_compile_halt (by kernel_rfl)⟩, ?_⟩
  intro V _ _ G _ X eF eD eV
  obtain ⟨o, P, hO, hbit, hK, hR, hS⟩ := PlaneHexGraph.parity_pipeline (X := (toLib X)) (eF := eF) (eD := eD) (eV := eV)
  have hF := PlaneHexGraph.card_face_le (toLib X)
  have hSd := PlaneHexGraph.card_dart_le (toLib X)
  have hm := edList_length_le (G := G)
  have hP : ∀ D ∈ X.defects, (toLib X).DualPath D (P D) (toLib X).outer := fun D hD => (hR D hD).1
  have hW : rotW (toLib X).toRot ≤ 27 * Fintype.card V + 16 := by unfold rotW; omega
  have hpW : ∀ p, (toLib X).pipeW p ≤
      Fintype.card V * Fintype.card V + p * p + p + 45 * Fintype.card V + 24 := by
    intro p; unfold PlaneHexGraph.pipeW; omega
  refine ⟨(List.range (Fintype.card G.Dart)).map o,
    fun D => (List.range (Fintype.card G.Dart)).map (PlaneHexGraph.cnt (toLib X) eF eD (-1) (P D)),
    fun p D z => ((PlaneHexGraph.kmatK (PlaneHexGraph.oDec (toLib X) eF eD o) (P D) z).det : ZMod p).val,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← toLib_rotEnc X]
    exact Machine.RunsWithin.mono hO hW (by omega)
  · intro D hD
    have h := (hR D hD).2
    exact Machine.RunsWithin.mono h hW (by omega)
  · intro p hp D hD z hz
    obtain ⟨h1, h2, h3⟩ := hS p hp D hD z hz
    have e : (toLib X).sigIn eF eD eV p o (PlaneHexGraph.cnt (toLib X) eF eD z (P D)) =
        X.sigIn eF eD eV p (fun t => ((List.range (Fintype.card G.Dart)).map o).getD t 0)
          (fun t => if z = -1 then ((List.range (Fintype.card G.Dart)).map
            (PlaneHexGraph.cnt (toLib X) eF eD (-1) (P D))).getD t 0 else 0) := by
      rw [toLib_sigIn X]
      refine sigIn_congr X eF eD eV p (fun t ht => (getD_map_range _ ht).symm)
        (fun t ht => ?_)
      rw [getD_map_range _ ht]
      unfold PlaneHexGraph.cnt
      by_cases hz' : z = -1 <;> simp [hz']
    have hdim := PlaneHexGraph.dim_sigIn (X := (toLib X)) (eF := eF) (eD := eD) (eV := eV) (p := p)
      (a := o) (b := PlaneHexGraph.cnt (toLib X) eF eD z (P D))
    have hprm := PlaneHexGraph.prm_sigIn (X := (toLib X)) (eF := eF) (eD := eD) (eV := eV) (p := p)
      (a := o) (b := PlaneHexGraph.cnt (toLib X) eF eD z (P D))
    have hdc := detCost_le _ hdim hprm
    rw [e] at h1 h2 h3 hdc
    have hb1 : 28 * (edList G).length + 18 ≤ 84 * Fintype.card V + 18 := by omega
    have hb2 : 9 * (Fintype.card V * Fintype.card V) + 22 * (edList G).length + 21 ≤
        9 * (Fintype.card V * Fintype.card V) + 66 * Fintype.card V + 21 := by omega
    exact ⟨_, _, Machine.RunsWithin.mono h1 (hpW p) hb1, Machine.RunsWithin.mono h2 (hpW p) hb2,
      Machine.RunsWithin.mono h3 (hpW p) hdc⟩
  · intro hfc p hp D hD
    have h := (parity_decision' (X := (toLib X)) (eF := eF) (eD := eD) hK hP 0).2.1
      hfc p hp D hD
    simpa using h
  · intro hfc N
    have h := (parity_decision' (X := (toLib X)) (eF := eF) (eD := eD) hK hP N).2.2 hfc
    refine le_trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun p _ => ?_))) h
    simp only [List.cons.injEq, and_true]
    exact Iff.rfl

end PfaffianRun

end FlipConnectivity
