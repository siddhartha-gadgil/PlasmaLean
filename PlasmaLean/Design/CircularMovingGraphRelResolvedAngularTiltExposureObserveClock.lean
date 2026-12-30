/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveLower
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockAll

/-! # A sufficient time scale using only four angular coefficients -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


/-- The two dipoles control the time scale once their joint rate reaches
the threshold. Below the threshold the tritium and fast helium
coefficients can shorten the interval. -/
def early (R : ℝ) (α : Fin 6 → ℝ) :=
  if R ≤ 1+α 0+α 2 then 1+α 0+α 2 else max (1+α 0+α 2) (max (α 1) (α 4))

theorem early_bounds (R : ℝ) (α : Fin 6 → ℝ) :
    early R α ∈ Icc (1+α 0+α 2) (Sensor.earlyClock R α) := by
  unfold early Sensor.earlyClock
  split
  · exact ⟨le_rfl,le_rfl⟩
  exact ⟨le_max_left ..,max_le (six_le _) (max_le (six_slot _ _) (six_slot _ _))⟩

theorem electric_all (d₀ : BalancedPulse b W S w Λ L F hi rate) (p : 0 < δ) :
    ∃ R > (0:ℝ), ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ t > (0:ℝ), early R α*t ≤ c →
      ‖normalizedElectric d t - affine d₀ (α 0) (α 2)‖ ≤ δ * (1+α 0+α 2) := by
  obtain ⟨R,k,c,q,j⟩ := electric_uniform d₀ p
  obtain ⟨a,u,w⟩ := electric_lower d₀ R p
  refine ⟨R,k,min c a,⟨lt_min q.1 u.1,(min_le_left ..).trans q.2⟩,?_⟩
  intro α hp d r t pt ht
  unfold early at ht
  split at ht
  next h => exact j α hp d r h t pt (ht.trans (min_le_left ..))
  next h =>
    have b : 1 ≤ 1+α 0+α 2 := (le_add_of_nonneg_right (hp 0)).trans
      (le_add_of_nonneg_right (hp 2))
    have z := le_of_not_ge h
    exact (w α hp (by linarith [hp 2]) (by linarith [hp 0]) d r t pt
      ((mul_le_mul_of_nonneg_right (max_le_max b le_rfl) pt.le).trans
        (ht.trans (min_le_right ..)))).trans (le_mul_of_one_le_right p.le b)


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
