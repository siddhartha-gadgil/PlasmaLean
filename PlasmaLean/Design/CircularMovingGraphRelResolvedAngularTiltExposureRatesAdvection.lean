/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesBound

/-! # Componentwise scaling commutes with the force field -/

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

theorem Pair.advect (h : a.Pair X Y) (g : Fin 6 → ℝ) (s q : ℝ) (D H : Space → Space) :
    Angular.advect q D H (a.shifted X Y g s) =
      Angular.advect q D H (X s) + scale (a.factor g) (Angular.advect q D H (Y s)) := by
  funext z
  have i := ((h.lead.test s).smooth z.2.1).differentiable (by simp) (z.1,z.2.2)
  have j := ((h.aux.test s).smooth z.2.1).differentiable (by simp) (z.1,z.2.2)
  have k : Angular.slot (a.shifted X Y g s) z.2.1 = Angular.slot (X s) z.2.1 +
      a.factor g z.2.1 • Angular.slot (Y s) z.2.1 := by
    funext v
    simp only [Angular.slot,shifted,scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [Angular.advect,Angular.derivative,k,fderiv_add i (j.const_smul _),fderiv_const_smul j]
  rw [Pi.add_apply,scale,mul_comm]
  rfl

theorem join {f g : Species.Phase → ℝ} {v : Fin 6 → ℝ} (p : ‖v‖ ≤ 1)
    (h : Angular.Bound (y • f) (η/2)) (k : Angular.Bound (y • g) (η/2)) :
    Angular.Bound (y • (f + scale v g)) η := by
  have b := scale_bound v k
  have j : y • scale v g = scale v (y • g) := by
    funext z
    simp only [scale,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [smul_add,j]
  exact (h.add (b.mono (mul_le_of_le_one_left k.nonneg p))).mono (add_halves _).le

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
