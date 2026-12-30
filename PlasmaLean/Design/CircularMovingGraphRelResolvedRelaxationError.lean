/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationDrop

/-! # Transferring an accuracy boundary through a uniform additive error -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

variable {Y H y h η ρ j R : ℝ}

def Accurate (Y H η t : ℝ) : Prop :=
  |Y - H*t^4| ≤ η*(H*t^4)

theorem accurate_iff (p : 0 < R) (q : 0 < t) :
    Accurate Y H η t ↔
      |Y / (R^2*t^4) - H / R^2| ≤ η*(H/R^2) := by
  have e : H / R^2 = H*t^4 / (R^2*t^4) := (mul_div_mul_right _ _ (pow_pos q 4).ne').symm
  rw [e,← sub_div,abs_div,abs_of_pos (by positivity : 0 < R^2*t^4),
    ← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity : 0 < R^2*t^4)]
  rfl

theorem early_error (i : 0 < ρ) (a : 0 < η) (b : η < 1) (q : 3*ρ ≤ η*h)
    (g : 3*ρ ≤ j) (u : |Y-y| ≤ ρ) (v : |H-h| ≤ ρ)
    (l : (1-η)*h+j ≤ y) (m : y ≤ h) :
    |Y-H| ≤ η*H := by
  obtain ⟨u₁,u₂⟩ := abs_le.mp u
  obtain ⟨v₁,v₂⟩ := abs_le.mp v
  have r := mul_le_mul_of_nonneg_left v₁ a.le
  have k := mul_le_mul_of_nonneg_right b.le i.le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem late_error (i : 0 < ρ) (a : 0 < η) (b : η < 1) (g : 3*ρ ≤ j)
    (u : |Y-y| ≤ ρ) (v : |H-h| ≤ ρ) (l : y+j ≤ (1-η)*h) :
    η*H < |Y-H| := by
  apply lt_of_lt_of_le _ (neg_le_abs _)
  have w := mul_le_mul_of_nonneg_left (abs_le.mp v).1 (sub_pos.mpr b).le
  linarith only [w,l,(abs_le.mp u).2,g,i,mul_pos a i]

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
