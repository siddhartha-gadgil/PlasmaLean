/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitPhysical

/-! # A magnetic tube bound on the number of initial thermal histories -/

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

variable {j : PulseSpecies}

/-- Number of initial thermal particles reaching U, without counting
multiple contacts more than once. The law is the unnormalized measured
history law, and the volume on the right is in reference coordinates. -/
theorem initial_mass (h : Measured r y K C) (e : Identifies k v ε)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (obs : ObservationDomain v W w Λ A D)
    (g : Controlled D r.system (position j) R)
    (a : α (position j).castSucc.castSucc = 0)
    (cap : ∀ᵐ z ∂R, Cap k (SI.light*Λ) z P)
    (small : k.window (SI.light*Λ) (position j) P < k.δ) (cover : U ⊆ k.sheet) :
    R (targets U (SI.light*Λ) 0) ≤ ENNReal.ofReal
      ((SI.light*Λ)^3 * volume.real (k.strip (k.window (SI.light*Λ) (position j) P)) *
        (10^20 * launchShare j)) := by
  let V := k.strip (k.window (SI.light*Λ) (position j) P)
  have l := mul_pos light_pos d.length
  have u : MeasurableSet V := k.strip_measurable _
  have m : MeasurableSet (Dilation.back (SI.light*Λ) ⁻¹' V) :=
    u.preimage (show Continuous (Dilation.back (SI.light*Λ)) by unfold Dilation.back; fun_prop).measurable
  have z : Dilation.back (SI.light*Λ) ⁻¹' V ⊆ protectedSI v W w Λ := by
    intro x i
    exact o (by
      change Dilation.back Λ (Spatial.back x) ∈ k.Ω
      rw [CompleteRun.scale_back]
      exact k.strip_subset small i)
  have b := count_le (aligned h e o) l (collisionless g a) cap small cover 0
  rw [r.residents_at_zero h.preserved obs m z j g.toProcess,
    r.stock h.preserved m z j,Dilation.volume_scale l u] at b
  exact b

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
