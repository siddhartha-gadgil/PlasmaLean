/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveFour

/-! # A uniform electric window independent of ash and neutron rates -/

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


/-- Fixed bounds on the two dipole rates. The tritium and fast helium
clocks may grow arbitrarily, the ash and neutron clocks are unrestricted. -/
theorem electric_lower (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (R : ℝ) (p : 0 < δ) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 0 ≤ R → α 2 ≤ R →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ t > (0:ℝ), tritiumHelium α*t ≤ c →
      ‖normalizedElectric d t - affine d₀ (α 0) (α 2)‖ ≤ δ := by
  by_contra! bad
  let v (n : ℕ) := ((n:ℝ)+1)⁻¹
  have q : ∀ n, v n ∈ Ioc (0:ℝ) 1 := fun n =>
    ⟨by unfold v; positivity,inv_le_one_of_one_le₀ (by norm_num)⟩
  have u : Tendsto v atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  choose α hp hl hr d r t pt m b using fun n => bad (v n) (q n)
  have lt : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun n => (pt n).le) (fun n => (le_mul_of_one_le_left (pt n).le
        (le_max_left 1 _)).trans (m n))

  have shrink (i : Fin 6) (le : ∀ n, α n i ≤ tritiumHelium (α n)) :
      Tendsto (fun n => α n i*t n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun n => mul_nonneg (hp n i) (pt n).le)
      (fun n => (mul_le_mul_of_nonneg_right (le n) (pt n).le).trans (m n))
  obtain ⟨n,j⟩ := hit d₀ R t α pt hp hl hr lt
    (shrink 1 fun _ => (le_max_left _ _).trans (le_max_right _ _))
    (shrink 4 fun _ => (le_max_right _ _).trans (le_max_right _ _)) p
  exact (b n).not_ge (j (d n) (r n))


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
