/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticBudget

/-! # One momentum bound for the homogeneous phase and all later entries -/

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


structure Support (b : Family J x (Spatial.chargeUnit ε) M 10) (i : Fin 4) (P : ℝ) : Prop where
  positive : 0 < P
  phase : Radius x i P
  source : ∀ t ∈ I, ∀ᵐ p ∂createdMomentum b i t, ‖p‖ ≤ P

theorem protected_nonempty (h : d.Preserved y r.cells) : (protectedSI v W w Λ).Nonempty := by
  let p := Forms.torusMap (Λ • v.pair.R) (Λ • v.pair.z) 0
  have a : p ∈ shieldInner v W w Λ := h.clear.first (mem_range_self _)
  refine ⟨SI.light • p,?_⟩
  change SI.light⁻¹ • (SI.light • p) ∈ shieldInner v W w Λ
  rwa [inv_smul_smul₀ light_pos.ne']

/-- A single realization bounds the source measure written in the
homogeneous variables. The support statement itself has no length
parameter and so applies to every realization with this family. -/
theorem support_exists (h : d.Preserved y r.cells) (i : Fin 4) :
    ∃ P, Support b i P := by
  obtain ⟨P,n,m⟩ := radius_exists x i
  refine ⟨max P (r.system.u i).R,n.trans_le (le_max_left _ _),?_,?_⟩
  · exact fun t ht => (m t ht).mono fun _ z => z.trans (le_max_left _ _)
  intro t ht
  have g := protectedSI_open.measure_pos volume (protected_nonempty h)
  have : NeZero (volume.restrict (protectedSI v W w Λ)) :=
    ⟨fun e => g.ne' (Measure.restrict_eq_zero.mp e)⟩
  obtain ⟨z,u⟩ := (slice_eq h ht i).exists
  rw [← u,sourceSlice]
  refine ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp ?_))
  filter_upwards [ae_restrict_mem measurableSet_ball] with p a
  rw [mem_ball,dist_zero_right] at a
  exact a.le.trans (le_max_right _ _)

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
