/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesTime
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesAngle

/-! # Residual of a rate-scaled trial at fixed angular jump -/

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


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

variable {a}

theorem Pair.time (h : a.Pair X Y) (g : Fin 6 → ℝ) (s : ℝ) :
    timeDer (a.shifted X Y g) s = timeDer X s + scale (a.factor g) (timeDer Y s) := by
  funext z
  simp only [timeDer,shifted,scale,Pi.add_apply]
  rw [deriv_fun_add ((h.lead.time z).differentiable (by simp) s)
    (((h.aux.time z).differentiable (by simp) s).mul_const _),deriv_mul_const_field]

theorem Pair.difference (h : a.Pair X Y) {g : Fin 6 → ℝ} (p : 0 < g 1)
    (u : ∀ i ∈ a.lost, 0 < g i) (s δ : ℝ) (f : Species.Phase → ℝ) :
    let V := a.shifted X Y g
    f - forced V s + ((g 1)⁻¹ • jump (Mixed.clock g) δ (V s) - lap (V s)) =
      (f - a.rhs X Y s) + scale (a.error g) (generator 1 (X s)) -
      scale (a.factor g) (timeDer Y s) +
      ((g 1)⁻¹ • jump (Mixed.clock g) δ (V s) - (g 1)⁻¹ • generator g (V s)) := by
  intro V
  rw [show forced V s = timeDer V s - lap (V s) by rfl,
    show a.rhs X Y s = timeDer X s - generator a.k (X s) - generator 1 (Y s) by rfl]
  unfold V
  rw [h.generator_eq p u,h.time]
  abel

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
