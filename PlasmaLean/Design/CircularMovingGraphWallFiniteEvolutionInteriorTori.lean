/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorSmallPatch

/-! # The two current-free marked tori persist through a compressive motion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

open WallPath WallPath.Nonlinear WallPath.Nonlinear.Evolution
open Evolution.Interior Material

namespace Device

variable {τ b : ℝ} (d : Device τ b) {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {ρ γ : ℝ}

theorem inside_pair : core d.pair.R d.pair.z ⊆ core d.v.R d.v.z :=
  d.pair.strict.subset.trans (subset_closure.trans d.pair.inside)

theorem pair_open : IsOpen (core d.pair.R d.pair.z) :=
  d.pair.one.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _

theorem pair_axis : circle 0 ∈ core d.pair.R d.pair.z := by
  obtain ⟨_,_,_,a,_,_,_,h,_⟩ := d.confinement
  exact h.inner (by simpa [circle_zero_distance] using a)

def Preserved (P : ℝ → Space ≃ₜ Space) (I : Set ℝ) :=
  ∀ t ∈ I, ∀ μ φ ψ : ℝ, 0 < μ →
    EmbeddedCurrentFreeTransform μ (pushField (P t) (d.v.field d.H))
      {⟨d.pair.R,d.pair.z,d.u₁.ι,φ⟩,⟨d.pair.S,d.pair.w,d.u₂.ι,ψ⟩} 0 (1/3)

theorem preserve (h : Cell (core d.pair.R d.pair.z) d.v.F P
    pulsePermeability 512696.52288 ρ γ I) : d.Preserved P I := by
  obtain ⟨U,o,sub,g⟩ := h.push_near
  have off₁ : range (torusMap d.pair.R d.pair.z) ⊆ U :=
    fun _ e => sub fun a => pathComponentIn_subset a e
  have off₂ : range (torusMap d.pair.S d.pair.w) ⊆ U :=
    fun _ e => sub fun a => pathComponentIn_subset (d.pair.strict.subset a) e
  intro t ht μ φ ψ p
  apply transform_local (d.pair.current μ φ ψ p)
  intro s hs z
  apply ((g t ht).2.1 _).symm.eventuallyEq_of_mem
  apply o.mem_nhds
  rcases hs with rfl|hs
  · exact off₁ (mem_range_self z)
  have a : s = ⟨d.pair.S,d.pair.w,d.u₂.ι,ψ⟩ := hs
  subst s
  exact off₂ (mem_range_self z)

end Device
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
