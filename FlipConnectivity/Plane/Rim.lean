module

public import FlipConnectivity.Plane.Bridge

/-!
# Cochains of walks

The cochain of a walk `W` (`walkCochain W`) counts, for each dart, how often `W` traverses it minus
how often `W` traverses its reverse. It is antisymmetric (`walkCochain_symm`); its sum over the
darts leaving a vertex `u` is `[u = start] - [u = end]` (`sum_walkCochain`); so the cochain of a
closed walk is closed in the combinatorial map of a hexagon system (`walkCochain_isClosed`).
Also `PlaneHexGraph.faceOf_rot_eq`: the face through `rot d` is the face through `d.symm`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FlipConnectivity

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem count_cons_ite {α : Type*} [DecidableEq α] (d z : α) (L : List α) :
    (d :: L).count z = L.count z + if z = d then 1 else 0 := by
  rw [List.count_cons]
  by_cases hz : z = d
  · subst hz; simp
  · simp [hz, Ne.symm hz]

/-- The cochain of a walk: how often it traverses a dart, minus how often its reverse. -/
noncomputable def walkCochain {a b : V} (W : G.Walk a b) (z : G.Dart) : ℚ :=
  (W.darts.count z : ℚ) - W.darts.count z.symm

theorem walkCochain_symm {a b : V} (W : G.Walk a b) (z : G.Dart) :
    walkCochain W z.symm = - walkCochain W z := by
  simp [walkCochain]

theorem sum_walkCochain {a b : V} (W : G.Walk a b) (u : V) :
    ∑ z ∈ univ.filter (fun z : G.Dart => z.fst = u), walkCochain W z =
      (if u = a then 1 else 0) - (if u = b then 1 else 0) := by
  classical
  induction W with
  | nil => simp [walkCochain]
  | @cons a a' b h p ih =>
    set d₀ : G.Dart := ⟨(a, a'), h⟩
    have e : ∀ z : G.Dart, walkCochain (SimpleGraph.Walk.cons h p) z =
        walkCochain p z + (if z = d₀ then 1 else 0) - (if z.symm = d₀ then 1 else 0) := by
      intro z
      simp only [walkCochain, SimpleGraph.Walk.darts_cons, count_cons_ite]
      push_cast; ring
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_sub_distrib, Finset.sum_add_distrib, ih]
    have h1 : ∑ z ∈ univ.filter (fun z : G.Dart => z.fst = u), (if z = d₀ then (1 : ℚ) else 0) =
        if u = a then 1 else 0 := by
      rw [Finset.sum_ite_eq']
      simp only [mem_filter, mem_univ, true_and]
      by_cases hu : u = a <;> simp [d₀, hu, eq_comm]
    have h2 : ∑ z ∈ univ.filter (fun z : G.Dart => z.fst = u),
        (if z.symm = d₀ then (1 : ℚ) else 0) = if u = a' then 1 else 0 := by
      have : ∀ z : G.Dart, (z.symm = d₀ ↔ z = d₀.symm) := fun z =>
        ⟨fun h => by rw [← h, SimpleGraph.Dart.symm_symm], fun h => by
          rw [h, SimpleGraph.Dart.symm_symm]⟩
      simp only [this]
      rw [Finset.sum_ite_eq']
      simp only [mem_filter, mem_univ, true_and]
      by_cases hu : u = a' <;> simp [d₀, hu, eq_comm]
    rw [h1, h2]; ring

theorem walkCochain_isClosed {G : SimpleGraph V} [DecidableRel G.Adj] (P : HexSystem G)
    {a b : V} (W : G.Walk a b) (hab : a = b) : P.cmap.IsClosed (walkCochain W) := by
  refine ⟨fun z => walkCochain_symm W z, fun d => ?_⟩
  rw [P.cmap_vert, sum_walkCochain, hab]
  ring

namespace PlaneHexGraph

variable (X : PlaneHexGraph G)

theorem faceOf_rot_eq (d : G.Dart) : faceOf X.rot (X.rot d) = faceOf X.rot d.symm := by
  have := X.toHexSystem.faceOf_rot_symm d.symm
  rwa [SimpleGraph.Dart.symm_symm] at this

end PlaneHexGraph

end FlipConnectivity
