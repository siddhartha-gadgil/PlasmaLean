/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumDual

/-! # The exact missing term in the rapid-scattering weak electric response -/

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


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

variable {θ : ℝ → Fin 6 → ℝ}
    {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}

theorem fixed_electric (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    Tendsto (normalizedElectric dc) (𝓝[>] 0) (𝓝 (affine d₀ (α 0) (α 2))) := by
  have y := (electric_quadratic dc ((slope_iff d₀ r p).mpr rfl)).const_smul (-2:ℝ)
  rw [smul_smul (-2:ℝ) (2⁻¹:ℝ),show (-2:ℝ)*2⁻¹ = -1 by norm_num,neg_one_smul,neg_neg] at y
  exact y.congr' (Eventually.of_forall fun t => (normalizedElectric_eq dc t).symm)

/-- For every fixed compact observation in a sufficiently dilute part of
the plasma, the electric response loses exactly the tritium moment when
tritium scatters fast enough. The choice of pulse at each parameter value
is arbitrary. -/
theorem FastPath.tested (f : FastPath α θ)
    (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement dc) (lim : ∀ t, Measurement (device t))
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (c : Cold d₀ a) (E : Space) :
    Tendsto (fun t => reader a E (normalizedElectric (device t) t))
      (𝓝[>] 0) (𝓝 (reader a E (affine d₀ (α 0) 0 - isolated d₀ 1))) := by
  have k := (f.delay r lim (value_mem ca.continuous ka) E).add (f.net_limit d₀ r lim ca ka c E)
  have z := (((reader a E).continuous.tendsto _).comp (fixed_electric d₀ r f.pos)).sub k
  rw [map_sub]
  rw [f.zero] at z
  simpa only [Function.comp_def,sub_add_cancel,sub_sub_cancel,zero_add] using z

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
