/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateDelayed

/-! # An area estimate uniform over angular rates and both crossing directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

variable {V Δ : ℝ} {H : Set Space}
open Gross.Tree.Kinetic.Joint

namespace Magnetic

variable {m : Mask k} {ℓ ρ : ℝ}

variable {L₀ M₀ t : ℝ} {j : PulseSpecies}

namespace Passage.Rice.Wait

theorem boundary (p : 0 < ℓ) (f : frontier H ⊆ U) :
    ∀ x ∈ frontier (Gross.region H ℓ), ℓ⁻¹ • x ∈ U := by
  let a : Space ≃ₜ Space := Homeomorph.smulOfNeZero ℓ p.ne'
  intro x h
  change x ∈ frontier (a '' H) at h
  rw [← a.image_frontier] at h
  obtain ⟨y,u,rfl⟩ := h
  change ℓ⁻¹ • (ℓ • y) ∈ U
  rw [inv_smul_smul₀ p.ne']
  exact f u

theorem uniform (b : Family J x (Spatial.chargeUnit ε) M 10)
    (f : Surface k v ε W U M₀) (w₀ : frontier H ⊆ U) {η : ℝ} (j : 0 < η) :
    ∀ᶠ d₀ : ℝ in atTop, ∀ w : ℝ, ∀ᶠ Λ in atTop,
      Encounter.LateAt b W H w Λ (d₀^2) η := by
  obtain ⟨m⟩ := mask_exists k f.geom.compact
  obtain ⟨T,h⟩ := Rapid.bounds m f.smooth f.geom.compact
  let L (i : Fin 4) := max 1 (Rapid.threshold T (radius b i) i)
  have budget : ∀ᶠ d₀ : ℝ in atTop, ∀ i,
      108*M₀*L i*Rapid.density b i/d₀ ≤ η := by
    apply eventually_all.mpr
    intro i
    exact ((tendsto_const_nhds.div_atTop tendsto_id).eventually (ge_mem_nhds j))
  have q : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have cost : ∀ᶠ Λ : ℝ in atTop, ∀ i,
      20*L i < k.δ*(SI.light*Λ) ∧ 12*L i ≤ SI.light*Λ := by
    apply eventually_all.mpr
    exact fun i => ((q.const_mul_atTop k.positive).eventually (eventually_gt_atTop _)).and
      (q.eventually (eventually_ge_atTop _))
  filter_upwards [budget,eventually_ge_atTop (1:ℝ)] with d₀ j₀ e
  intro w
  filter_upwards [cost,q.eventually (eventually_ge_atTop 1),f.safe w] with Λ l g u
  intro L' F K C A D S y hi α d r Q h₀ obs h₁ y₁ i σ _ h₂
  obtain ⟨G,H₁,H₂,H₃⟩ := majorant h₀ f u obs (h₁ i).toProcess (radius_spec h₀ i) h
    e h₂ (zero_lt_one.trans_le (le_max_left _ _)) (le_max_right _ _) g (l i).1 (l i).2
    (boundary (mul_pos light_pos d.length) w₀) (y₁ i) σ
  exact ⟨G,H₁,H₂,H₃.trans (mul_le_mul_of_nonneg_right (j₀ i) (sq_nonneg _))⟩

end Passage.Rice.Wait
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
