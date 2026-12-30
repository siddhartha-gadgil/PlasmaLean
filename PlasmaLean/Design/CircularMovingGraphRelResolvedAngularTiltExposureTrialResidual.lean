/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTrialIntegral

/-! # The tritium residual has zero current in every momentum ball -/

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


variable {X : ℝ → Species.Phase → ℝ}

namespace Trial
variable {r : ℝ}

def radial (r a : ℝ) (p : Space) :=
  Real.exp (-(2/(max r ‖p‖)^3)*a)/(max r ‖p‖)^3

theorem radial_cont (b : 0 < r) (a : ℝ) : Continuous (radial r a) := by
  have p (x : Space) : (max r ‖x‖)^3 ≠ 0 := (pow_pos (b.trans_le (le_max_left ..)) _).ne'
  have k : Continuous (fun x : Space => (max r ‖x‖)^3) :=
    (continuous_const.max continuous_id.norm).pow 3
  exact (((continuous_const.div k p).neg.mul continuous_const).rexp).div k p

private theorem multiplier_first (u l x d y : ℝ) :
    u * (d + 2/y*x) - u*(d - 1/y*l) = u / y * (l + 2*x) := by
  ring

theorem residual_first (d : ∀ t z, X t z ≠ 0 → r ≤ ‖z.2.2‖)
    (s t : ℝ) (x p : Space) :
    (change r s X t - tilted r s (forced X) t) (x,1,p) =
      radial r (s-t) p * (Bath.AngleTest.lap (fun u => X t (x,1,u)) p + 2*X t (x,1,p)) := by
  simp only [Pi.sub_apply,change,tilted,forced,lap,primary,tilt,decay,radial,ite_true]
  by_cases b : r ≤ ‖p‖
  · rw [max_eq_right b]
    exact multiplier_first _ _ _ _ _
  have o (v : Space) (e : ‖v‖ < r) : X t (x,1,v) = 0 :=
    Classical.byContradiction fun j => e.not_ge (d t (x,1,v) j)
  rw [outside (f:=fun u => X t (x,1,u)) o (lt_of_not_ge b),o p (lt_of_not_ge b)]
  simp only [mul_zero,add_zero,sub_zero,sub_self]

theorem residual (h : Profile X) (k : Profile (forced X))
    (d : ∀ t z, X t z ≠ 0 → r ≤ ‖z.2.2‖)
    (p : 0 < r) (q L s t : ℝ) :
    current q L (pack (change r s X t)) =
      current q L (pack (tilted r s (forced X) t)) := by
  have a := change_mem h p s t
  have b := weight_mem k p s t
  rw [← sub_eq_zero,← map_sub,pack_sub a b,current_pack _ _ (a.sub b)]
  refine Lp.ext ((toCurrent_eq _ _ (a.sub b)).trans (EventuallyEq.trans ?_
      (Lp.coeFn_zero _ _ _).symm))
  filter_upwards [sections (a.sub b)] with z m
  refine Dipole.cancel q L m (h.fiber t z 1) (radial_cont p (s-t))
    (fun l u => by simp [radial]) (residual_first d s t z) ?_
  intro i y v
  simp [change,tilted,forced,lap,primary,decay,y]

end Trial

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
