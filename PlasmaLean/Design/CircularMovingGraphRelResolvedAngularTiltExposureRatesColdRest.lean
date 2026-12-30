/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesColdSlow

/-! # Product slots have zero launch drift on every uniform tritium orbit -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

namespace Rates
variable (a : Rates)

theorem product_drift (j : UniformSeed d H) (z : Species.Phase) (l : 3 ≤ z.2.1) :
    advect (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ) H z = 0 := by
  have off : Angular.slot H z.2.1 = 0 := by
    have u : z.2.1 ≠ 1 := ne_of_gt (lt_of_lt_of_le (by decide) l)
    have e : Angular.slot H z.2.1 =
        Angular.slot (launch x (chargeUnit ε) (J.state w Λ (S (w/Λ)))) z.2.1 :=
      funext fun _ => j.fixed _ u
    rw [e]
    generalize z.2.1 = k at l ⊢
    fin_cases k <;> first | rfl | norm_num at l
  rw [advect,Angular.derivative,off,fderiv_zero]
  rfl

theorem masked_drive (d : BalancedPulse b W S w Λ L F hi rate) (j : UniformSeed d H)
    (t : ℝ) (z : Space) (m : Species.Momentum)
    (u : collision (d.evolution.run 0).source 0 (data H) (z,m) = 0) :
    a.rateMask L t m * drive d H (z,m) =
      Exposure.rateMask L t m * drive d H (z,m) := by
  by_cases l : 3 ≤ m.1
  · rw [drive,Pi.sub_apply,u,product_drift j (z,m) l,sub_zero,mul_zero,mul_zero]
  rcases m with ⟨k,p⟩
  change ¬ 3 ≤ k at l
  fin_cases k
  · simp [rateMask,Exposure.rateMask,a.d]
  · simp [rateMask,Exposure.rateMask,a.t]
  · simp [rateMask,Exposure.rateMask,a.e]
  all_goals exact False.elim (l (by decide))

end Rates

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
