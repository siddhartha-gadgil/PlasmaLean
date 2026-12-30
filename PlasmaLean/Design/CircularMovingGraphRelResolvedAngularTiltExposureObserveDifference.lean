/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveAngle

/-! # The additional tritium discrepancy is proportional to its exposure -/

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


namespace Observe

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {a : Rates} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison

variable {G : Species.Phase → ℝ}

theorem Path.difference (h : Path a R y α) (j : a.Pair X Y) (n : ℕ)
    (u : ∀ i ∈ a.lost, 0 < lift y α n i) (s δ : ℝ)
    (v : a.rhs X Y s = G - generator (primary 1) (X s)) (f : Species.Phase → ℝ) :
    let V := a.shifted X Y (lift y α n)
    f - forced V s + ((y n)⁻¹ • jump (Mixed.clock (α n)) δ (V s) - lap (V s)) =
      (f - G) + Rates.scale (a.error (lift y α n)) (generator 1 (X s)) -
      Rates.scale (a.factor (lift y α n)) (Rates.timeDer Y s) +
      (α n 1 / y n) • generator (primary 1) (X s) +
      ((y n)⁻¹ • jump (Mixed.clock (α n)) δ (V s) - (y n)⁻¹ • generator (α n) (V s)) := by
  intro V
  have w := congrArg (· + generator (primary 1) (X s)) v
  rw [sub_add_cancel] at w
  rw [show forced V s = Rates.timeDer V s - lap (V s) by rfl,← w,
    show a.rhs X Y s = Rates.timeDer X s - generator a.k (X s) - generator 1 (Y s) by rfl]
  unfold V
  rw [h.generator_eq j n u,j.time]
  abel

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
