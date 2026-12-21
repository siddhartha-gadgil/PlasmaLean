/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFiniteTurns
public import PlasmaLean.Design.CircularLocalReturn
public import PlasmaLean.Theory.Circular.InvariantBoundary

/-! # Stability of the circular axis from invariant section boundaries -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Real Set Harmonic Axis Filter
open scoped Topology

/-- Nearby field lines stay uniformly close to the axis throughout
every forward turn, including the arcs between successive sections. -/
def StableAxis {p : Poly} (g : Flow p (2*π)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 (0:Plane), ∀ n : ℕ,
    let w := g.returnMap^[n] z
    g.u w 0 = w ∧ ∀ t ∈ Icc 0 (2*π),
      HasDerivAt (g.u w) (speed p t (g.u w t)) t ∧
      0 < 1+(g.u w t).1 ∧ 1/2 < density p t (g.u w t).1 (g.u w t).2 ∧
      ‖g.u w t‖ < ε

/-- Arbitrarily small invariant section boundaries suffice for stability.
The local return is injective on a common neighborhood, so its iterates
cannot leave the interior component containing the axis. -/
theorem stable_of_boundaries {p : Poly} (g : Flow p (2*π))
    (hh : IsHarmonic p) (hp : Seed.Fits p)
    (inv : ∀ V ∈ 𝓝 (0:Plane), ∃ K ⊆ V, SectionRegion K ∧
      g.returnMap '' frontier K = frontier K) : g.StableAxis := by
  intro ε hε
  obtain ⟨e,src,h0,eq⟩ := g.local_return hh hp
  have good := g.solution.and (g.small hh hp ε hε)
  obtain ⟨K,sub,hk,boundary⟩ := inv _ (inter_mem (e.open_source.mem_nhds src) good)
  have ks : K ⊆ e.source := sub.trans inter_subset_left
  have cf : ContinuousOn g.returnMap K := (e.continuousOn.mono ks).congr (eq.mono ks).symm
  have inj : InjOn g.returnMap K := by
    intro x hx y hy h
    exact e.injOn (ks hx) (ks hy) ((eq (ks hx)).trans (h.trans (eq (ks hy)).symm))
  have zero : g.returnMap 0 = 0 := (eq src).symm.trans h0
  obtain ⟨U,hu,usub,maps⟩ := invariant_neighbourhood hk cf inj zero boundary
  filter_upwards [hu] with z hz n
  obtain ⟨sol,small⟩ := (sub (usub (maps.iterate n hz))).2
  refine ⟨sol.1,?_⟩
  intro t ht
  have ht' : t ∈ Icc (-(2*π)) (2*π) :=
    ⟨(neg_nonpos.mpr (by positivity)).trans ht.1,ht.2⟩
  obtain ⟨hd,hx,hdens⟩ := sol.2 t ht'
  exact ⟨hd,hx,hdens,small t ht'⟩

end PlasmaLean.Circular.Construction.Flow
