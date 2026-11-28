module

public import FlipConnectivity.Map.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Periods and orbit sizes

For a permutation `σ` of a finite type, `period σ d` is the least `p > 0` with `σ^p d = d`. The
orbit of `d` is `{σ^i d | i < period σ d}`, of size `period σ d`. A map `π` with
`π ∘ σ̂ = σ ∘ π` maps orbits onto orbits.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FlipConnectivity

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem exists_period (σ : Equiv.Perm D) (d : D) : ∃ p, 0 < p ∧ (σ ^ p) d = d :=
  ⟨orderOf σ, (isOfFinOrder_of_finite σ).orderOf_pos, by rw [pow_orderOf_eq_one]; rfl⟩

open Classical in
/-- The least positive `p` with `σ^p d = d`. -/
noncomputable def period (σ : Equiv.Perm D) (d : D) : ℕ := Nat.find (exists_period σ d)

section

variable (σ : Equiv.Perm D) (d : D)

theorem period_pos : 0 < period σ d := by
  classical
  exact (Nat.find_spec (exists_period σ d)).1

theorem pow_period : (σ ^ period σ d) d = d := by
  classical
  exact (Nat.find_spec (exists_period σ d)).2

theorem period_le {n : ℕ} (hn : 0 < n) (h : (σ ^ n) d = d) : period σ d ≤ n := by
  classical
  exact Nat.find_min' (exists_period σ d) ⟨hn, h⟩

theorem pow_mul_period (k : ℕ) : (σ ^ (period σ d * k)) d = d := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_period, ih]

theorem pow_mod_period (n : ℕ) : (σ ^ n) d = (σ ^ (n % period σ d)) d := by
  conv_lhs => rw [← Nat.mod_add_div n (period σ d), pow_add, Equiv.Perm.mul_apply,
    pow_mul_period]

theorem pow_injOn {i j : ℕ} (hi : i < period σ d) (hj : j < period σ d)
    (h : (σ ^ i) d = (σ ^ j) d) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi h.symm (by omega)).symm
  have hji : (σ ^ (j - i)) d = d := by
    apply (σ ^ i).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij]
    exact h.symm
  rcases Nat.eq_zero_or_pos (j - i) with h0 | h0
  · omega
  · have := period_le σ d h0 hji
    omega

theorem sameCycle_iff_exists_pow_lt {y : D} :
    σ.SameCycle d y ↔ ∃ i < period σ d, (σ ^ i) d = y := by
  constructor
  · intro h
    obtain ⟨n, -, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨n % period σ d, Nat.mod_lt _ (period_pos σ d), (pow_mod_period σ d n).symm⟩
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, by simp⟩

theorem orbitOf_eq_image : orbitOf σ d = (range (period σ d)).image (fun i => (σ ^ i) d) := by
  ext y
  simp only [mem_orbitOf, sameCycle_iff_exists_pow_lt, mem_image, mem_range]

theorem card_orbitOf : (orbitOf σ d).card = period σ d := by
  rw [orbitOf_eq_image, card_image_of_injOn, card_range]
  intro i hi j hj h
  exact pow_injOn σ d (by simpa using hi) (by simpa using hj) h

end

end FlipConnectivity
