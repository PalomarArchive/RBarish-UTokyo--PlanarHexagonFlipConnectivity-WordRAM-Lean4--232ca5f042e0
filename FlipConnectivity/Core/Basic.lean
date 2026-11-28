module

public import FlipConnectivity.Local

/-!
# The combinatorial core: hexagons, alternation and flips

Hypotheses `HexSystem.CoreHyp`: hexagons are faces, the sector property, no fixed dart of `rot`,
and degree at most three. Under them:

* `prev x = (rot⁻¹ x).symm` is the dart of the hexagon before `x`;
* a hexagon is alternating in a perfect matching `N` iff at each of its vertices one of its two
  edges is matched (`isAlternating_iff`), and then it contains the matched dart at each of its
  vertices or its reverse (`alt_contains`);
* flipping pairwise disjoint alternating hexagons gives a perfect matching
  (`flip_isPerfectMatching`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FlipConnectivity

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace HexSystem

variable (P : HexSystem G)

/-- The hypotheses on hexagons used by the combinatorial core. -/
structure CoreHyp : Prop where
  faces : P.HexesAreFaces
  sectors : P.Sectors
  rot_ne : ∀ d, P.rot d ≠ d
  deg3 : ∀ d, P.rot (P.rot (P.rot d)) = d ∨ P.rot (P.rot d) = d

/-- The vertices of a hexagon. -/
def faceVerts (H : Finset G.Dart) : Finset V := H.image fun d => d.fst

/-- The edge of `x` is matched in `N`. -/
abbrev MatchedDart (N : G.Subgraph) (x : G.Dart) : Prop := N.Adj x.fst x.snd

/-- The dart before `x` along its face. -/
def prev (x : G.Dart) : G.Dart := (P.rot.symm x).symm

variable {P}

theorem matched_symm (N : G.Subgraph) (x : G.Dart) : MatchedDart N x.symm ↔ MatchedDart N x :=
  N.adj_comm _ _

theorem eq_of_matched {N : G.Subgraph} (hN : N.IsPerfectMatching) {x y : G.Dart} (h : x.fst = y.fst)
    (hx : MatchedDart N x) (hy : MatchedDart N y) : x = y := by
  obtain ⟨w, -, hw⟩ := hN.1 (hN.2 x.fst)
  have e1 := hw _ hx
  have e2 := hw y.snd (h ▸ hy)
  exact SimpleGraph.Dart.ext _ _ (Prod.ext h (e1.trans e2.symm))

theorem exists_matched {N : G.Subgraph} (hN : N.IsPerfectMatching) (v : V) :
    ∃ x : G.Dart, x.fst = v ∧ MatchedDart N x := by
  obtain ⟨w, hw, -⟩ := hN.1 (hN.2 v)
  exact ⟨⟨(v, w), N.adj_sub hw⟩, rfl, hw⟩

theorem next_prev (x : G.Dart) : P.next (P.prev x) = x := by
  simp [next_eq, prev]

theorem prev_next (x : G.Dart) : P.prev (P.next x) = x := by
  simp [next_eq, prev]

theorem prev_snd (x : G.Dart) : (P.prev x).snd = x.fst := by
  simp only [prev, SimpleGraph.Dart.symm_toProd, Prod.snd_swap]
  have := P.rot_fst (P.rot.symm x)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem prev_symm_fst (x : G.Dart) : (P.prev x).symm.fst = x.fst := by
  rw [SimpleGraph.Dart.symm_toProd, Prod.fst_swap, prev_snd]

theorem rot_prev_symm (x : G.Dart) : P.rot (P.prev x).symm = x := by
  simp [prev]

theorem prev_mem (hf : P.HexesAreFaces) {H : Finset G.Dart} (hH : H ∈ P.hexes) {x : G.Dart}
    (hx : x ∈ H) : P.prev x ∈ H := by
  rw [← hf H hH x hx, faceOf_eq_orbitOf, mem_orbitOf]
  refine ⟨-1, ?_⟩
  rw [zpow_neg, zpow_one]
  apply (faceNext P.rot).injective
  rw [show (faceNext P.rot) ((faceNext P.rot)⁻¹ x) = x by simp]
  exact (next_prev x).symm

theorem hex_eq_of_mem (hf : P.HexesAreFaces) {H H' : Finset G.Dart} (hH : H ∈ P.hexes)
    (hH' : H' ∈ P.hexes) {x : G.Dart} (hx : x ∈ H) (hx' : x ∈ H') : H = H' :=
  (hf H hH x hx).symm.trans (hf H' hH' x hx')

variable (hc : P.CoreHyp)
include hc

/-- **Alternation, vertex by vertex.** -/
theorem isAlternating_iff {N : G.Subgraph} (hN : N.IsPerfectMatching) {H : Finset G.Dart}
    (hH : H ∈ P.hexes) :
    P.IsAlternating N H ↔ ∀ x ∈ H, MatchedDart N x ∨ MatchedDart N (P.prev x) := by
  constructor
  · intro h x hx
    have := h _ (prev_mem hc.faces hH hx)
    rw [next_prev] at this
    by_cases hd : MatchedDart N x
    · exact Or.inl hd
    · exact Or.inr (this.2 hd)
  · intro h x hx
    have h1 := h _ (next_mem hc.faces hH hx)
    rw [prev_next] at h1
    constructor
    · intro hd hd'
      -- `x.symm` and `next x` both leave the head of `x`
      have e := eq_of_matched hN (by rw [P.next_fst]; rfl) ((matched_symm N x).2 hd) hd'
      exact hc.rot_ne x.symm (by rw [← P.next_eq]; exact e.symm)
    · intro hd
      rcases h1 with h1 | h1
      · exact absurd h1 hd
      · exact h1

/-- An alternating hexagon contains the matched dart at each of its vertices, or its reverse. -/
theorem alt_contains {N : G.Subgraph} (hN : N.IsPerfectMatching) {H : Finset G.Dart}
    (hH : H ∈ P.hexes) (halt : P.IsAlternating N H) {x n : G.Dart} (hx : x ∈ H)
    (hn : n.fst = x.fst) (hd : MatchedDart N n) : n = x ∨ n.symm ∈ H := by
  rcases (isAlternating_iff hc hN hH).1 halt x hx with h | h
  · exact Or.inl (eq_of_matched hN hn hd h)
  · right
    have : n = (P.prev x).symm :=
      eq_of_matched hN (by rw [hn, prev_symm_fst]) hd ((matched_symm N _).2 h)
    rw [this, SimpleGraph.Dart.symm_symm]
    exact prev_mem hc.faces hH hx

/-! ### Flips -/

theorem onBoundary_iff (S : Finset (Finset G.Dart)) (x : G.Dart) :
    OnBoundary S x.fst x.snd ↔ ∃ H ∈ S, x ∈ H ∨ x.symm ∈ H := by
  simp only [OnBoundary]
  constructor
  · rintro ⟨H, hH, d, hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨H, hH, Or.inl (by rwa [← SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)])⟩
    · exact ⟨H, hH, Or.inr (by
        have : d = x.symm := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
        rwa [← this])⟩
  · rintro ⟨H, hH, h | h⟩
    · exact ⟨H, hH, x, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨H, hH, x.symm, h, Or.inr ⟨rfl, rfl⟩⟩

omit hc in
theorem matched_flip (N : G.Subgraph) (S : Finset (Finset G.Dart)) (x : G.Dart) :
    MatchedDart (flip N S) x ↔ (MatchedDart N x ↔ ¬ OnBoundary S x.fst x.snd) := by
  simp only [MatchedDart, flip]
  exact ⟨fun h => h.2, fun h => ⟨x.adj, h⟩⟩

/-- Hexagons are pairwise disjoint: no two share a vertex. -/
def PairwiseDisjoint (S : Finset (Finset G.Dart)) : Prop :=
  ∀ H ∈ S, ∀ H' ∈ S, H ≠ H' → Disjoint (faceVerts H) (faceVerts H')

omit hc in
theorem mem_faceVerts {H : Finset G.Dart} {v : V} : v ∈ faceVerts H ↔ ∃ x ∈ H, x.fst = v := by
  simp [faceVerts]

/-- The darts at a vertex of a hexagon that lie on the hexagon's edges. -/
theorem dart_at_hex {H : Finset G.Dart} (hH : H ∈ P.hexes) {x z : G.Dart} (hx : x ∈ H)
    (hz : z.fst = x.fst) : (z ∈ H → z = x) ∧ (z.symm ∈ H → z = (P.prev x).symm) := by
  refine ⟨fun h => eq_of_fst_eq hH h hx hz, fun h => ?_⟩
  have h1 := next_mem hc.faces hH h
  have : P.next z.symm = x := eq_of_fst_eq hH h1 hx (by rw [P.next_fst]; exact hz)
  rw [← this, prev_next, SimpleGraph.Dart.symm_symm]

theorem faceVerts_of_symm_mem {H : Finset G.Dart} (hH : H ∈ P.hexes) {z : G.Dart}
    (hz : z.symm ∈ H) :
    z.fst ∈ faceVerts H :=
  mem_faceVerts.2 ⟨P.next z.symm, next_mem hc.faces hH hz, by rw [P.next_fst]; rfl⟩

/-- **Flips of disjoint alternating hexagons are perfect matchings.** -/
theorem flip_isPerfectMatching {N : G.Subgraph} (hN : N.IsPerfectMatching)
    {S : Finset (Finset G.Dart)} (hS : S ⊆ P.hexes) (hdisj : PairwiseDisjoint S)
    (halt : ∀ H ∈ S, P.IsAlternating N H) : (flip N S).IsPerfectMatching := by
  classical
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  -- a boundary edge at `v` belongs to the unique hexagon of `S` through `v`
  have bd : ∀ z : G.Dart, z.fst = v → OnBoundary S z.fst z.snd →
      ∃ H ∈ S, (z ∈ H ∨ z.symm ∈ H) ∧ v ∈ faceVerts H := by
    intro z hz hb
    obtain ⟨H, hH, h⟩ := (onBoundary_iff hc S z).1 hb
    refine ⟨H, hH, h, ?_⟩
    rcases h with h | h
    · exact mem_faceVerts.2 ⟨z, h, hz⟩
    · rw [← hz]; exact faceVerts_of_symm_mem hc (hS hH) h
  obtain ⟨n, hnv, hnd⟩ := exists_matched hN v
  by_cases hv : ∃ H ∈ S, v ∈ faceVerts H
  · obtain ⟨H, hHS, hvH⟩ := hv
    obtain ⟨x, hx, hxv⟩ := mem_faceVerts.1 hvH
    have hH := hS hHS
    have uniq : ∀ H' ∈ S, v ∈ faceVerts H' → H' = H := by
      intro H' hH' hv'
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj H' hH' H hHS hne) hv' hvH
    have hxy : x ≠ (P.prev x).symm := by
      intro h
      have := congrArg P.rot h
      rw [rot_prev_symm] at this
      exact hc.rot_ne x this
    -- the matched dart of the flip at `v`
    rcases alt_contains hc hN hH (halt H hHS) hx (hnv.trans hxv.symm) hnd with hn | hn
    · -- `N` uses `x`; the flip uses the other edge of `H` at `v`
      refine ⟨(P.prev x).symm.snd, ?_, ?_⟩
      · have e : (P.prev x).symm.fst = v := by rw [prev_symm_fst, hxv]
        rw [← e]
        show MatchedDart (flip N S) (P.prev x).symm
        rw [matched_flip, onBoundary_iff hc]
        have hb : ∃ H' ∈ S, (P.prev x).symm ∈ H' ∨ (P.prev x).symm.symm ∈ H' :=
          ⟨H, hHS, Or.inr (by rw [SimpleGraph.Dart.symm_symm]; exact prev_mem hc.faces hH hx)⟩
        simp only [hb, not_true_eq_false, iff_false]
        intro hd
        have e2 := eq_of_matched hN
          (show n.fst = (P.prev x).symm.fst by rw [prev_symm_fst, hnv, hxv])
          hnd hd
        exact hxy (hn.symm.trans e2)
      · intro w hw
        let z : G.Dart := ⟨(v, w), (flip N S).adj_sub hw⟩
        have hz : MatchedDart (flip N S) z := hw
        rw [matched_flip] at hz
        by_cases hb : OnBoundary S z.fst z.snd
        · obtain ⟨H', hH', hz', hv'⟩ := bd z rfl hb
          rw [uniq H' hH' hv'] at hz'
          have hzd : ¬ MatchedDart N z := fun h => (hz.1 h) hb
          have hfx : z.fst = x.fst := hxv.symm
          rcases hz' with hz' | hz'
          · have := (dart_at_hex hc hH hx hfx).1 hz'
            exact absurd (this ▸ hn ▸ hnd) hzd
          · have := (dart_at_hex hc hH hx hfx).2 hz'
            have : w = (P.prev x).symm.snd := by rw [← this]
            exact this
        · have hzd : MatchedDart N z := hz.2 hb
          have := eq_of_matched hN (show z.fst = n.fst by rw [hnv]) hzd hnd
          exfalso; apply hb
          rw [onBoundary_iff hc]
          exact ⟨H, hHS, Or.inl (by rw [this, hn]; exact hx)⟩
    · -- `N` uses the reverse of a dart of `H`; the flip uses `x`
      have hn' : n = (P.prev x).symm := (dart_at_hex hc hH hx (hnv.trans hxv.symm)).2 hn
      refine ⟨x.snd, ?_, ?_⟩
      · rw [← hxv]
        show MatchedDart (flip N S) x
        rw [matched_flip, onBoundary_iff hc]
        have hb : ∃ H' ∈ S, x ∈ H' ∨ x.symm ∈ H' := ⟨H, hHS, Or.inl hx⟩
        simp only [hb, not_true_eq_false, iff_false]
        intro hd
        exact hxy (hn' ▸ eq_of_matched hN (by rw [hxv, hnv]) hd hnd)
      · intro w hw
        let z : G.Dart := ⟨(v, w), (flip N S).adj_sub hw⟩
        have hz : MatchedDart (flip N S) z := hw
        rw [matched_flip] at hz
        by_cases hb : OnBoundary S z.fst z.snd
        · obtain ⟨H', hH', hz', hv'⟩ := bd z rfl hb
          rw [uniq H' hH' hv'] at hz'
          have hzd : ¬ MatchedDart N z := fun h => (hz.1 h) hb
          have hfx : z.fst = x.fst := hxv.symm
          rcases hz' with hz' | hz'
          · have := (dart_at_hex hc hH hx hfx).1 hz'
            rw [← this]
          · have := (dart_at_hex hc hH hx hfx).2 hz'
            exact absurd (this ▸ hn' ▸ hnd) hzd
        · have hzd : MatchedDart N z := hz.2 hb
          have := eq_of_matched hN (show z.fst = n.fst by rw [hnv]) hzd hnd
          exfalso; apply hb
          rw [onBoundary_iff hc]
          refine ⟨H, hHS, Or.inr ?_⟩
          rw [this, hn']
          rw [SimpleGraph.Dart.symm_symm]; exact prev_mem hc.faces hH hx
  · -- no hexagon of `S` through `v`: nothing changes at `v`
    push Not at hv
    have nb : ∀ z : G.Dart, z.fst = v → ¬ OnBoundary S z.fst z.snd := by
      intro z hz hb
      obtain ⟨H, hH, -, hvH⟩ := bd z hz hb
      exact hv H hH hvH
    refine ⟨n.snd, ?_, ?_⟩
    · show (flip N S).Adj v n.snd
      have : MatchedDart (flip N S) n := by
        rw [matched_flip]
        exact ⟨fun _ => nb n hnv, fun _ => hnd⟩
      rwa [← hnv]
    · intro w hw
      let z : G.Dart := ⟨(v, w), (flip N S).adj_sub hw⟩
      have hz : MatchedDart (flip N S) z := hw
      rw [matched_flip] at hz
      have hzd : MatchedDart N z := hz.2 (nb z rfl)
      have := eq_of_matched hN (show z.fst = n.fst by rw [hnv]) hzd hnd
      rw [← this]

end HexSystem

end FlipConnectivity
