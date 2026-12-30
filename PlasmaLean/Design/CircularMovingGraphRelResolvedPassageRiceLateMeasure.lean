/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateArea
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateMass

/-! # Sum of measured time-window charges on one marked surface -/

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

variable {T : ℝ}

theorem measured (h : Measured r y K C) (f : Surface k v ε W U M₀)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    (s : Support b i P) (j : Rapid.Bounds m T)
    (u : Width k i T P (SI.light*Λ) (α i.castSucc.castSucc) ρ Δ)
    (J' : Finset ℕ) :
    (∫ z, debt R U (SI.light*Λ) Δ J' z ∂R) ≤
      (SI.light*Λ)^3 * volume.real (k.strip (3*ρ)) * (entryDensity b i).toReal * 9 +
      (SI.light*Λ)^3 * volume.real (k.strip (3*ρ)) * Occupation.amount x i 0 * 9 * (2/Δ) := by
  have := g.finite
  have a := aligned h f.geom.identifies o
  have q : shell k (SI.light*Λ) ρ ⊆ protectedSI v W w Λ :=
    fun _ z => inside_zone o (k.strip_subset
      (by linarith only [u.positive,u.small] : 3*ρ < k.δ) z)
  have z := shell_meas k (SI.light*Λ) ρ
  have p := q.trans obs.inner
  have t : volume (shell k (SI.light*Λ) ρ) ≠ ⊤ :=
    measure_ne_top_of_subset p obs.regular.bd.measure_lt_top.ne
  rw [(debt_integral U _ _ J').2]
  refine (summed j u f.smooth a ?_ obs.regular g f.geom.marks
    (path_cap h.preserved o s g) (incoming_cap h.preserved o s)
    (occupied_cap h.preserved o s.phase obs.regular) J').trans_eq ?_
  · intro y
    rw [frequency,r.rate_eq]
  · rw [initial h.preserved g z q p t,
      activity h.preserved obs.regular z q p i,shell,
      Dilation.volume_scale (mul_pos light_pos d.length) (k.strip_measurable _)]

end Passage.Rice.Wait
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
