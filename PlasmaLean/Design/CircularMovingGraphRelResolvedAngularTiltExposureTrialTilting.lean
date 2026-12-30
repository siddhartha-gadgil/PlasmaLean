/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTrialCancel
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSemigroup

/-! # Smooth time weights on the annular momentum support -/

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

def decay (r : ℝ) (y : Species.Momentum) : ℝ :=
  if y.1 = 1 then 2/(max r ‖y.2‖)^3 else 0

def tilt (r a : ℝ) (y : Species.Momentum) := Real.exp (-decay r y * a)

def tilted (r s : ℝ) (X : ℝ → Species.Phase → ℝ) (u : ℝ) (z : Species.Phase) :=
  tilt r (s-u) z.2 * X u z

def change (r s : ℝ) (X : ℝ → Species.Phase → ℝ) (u : ℝ) (z : Species.Phase) :=
  tilt r (s-u) z.2 * (deriv (fun t => X t z) u + decay r z.2 * X u z)

theorem decay_cont (p : 0 < r) : Continuous (decay r) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  by_cases h : i = 1
  · simp only [decay,h,ite_true]
    exact continuous_const.div (continuous_const.max continuous_id.norm |>.pow 3)
      (fun x => (pow_pos (p.trans_le (le_max_left ..)) _).ne')
  simp only [decay,h,ite_false]
  exact continuous_const

theorem scaled_cont (p : 0 < r) (s : ℝ) :
    Continuous (fun l : ℝ × Species.Phase => tilt r (s-l.1) l.2.2) :=
  (((decay_cont p).comp (continuous_snd.comp continuous_snd)).neg.mul
    (continuous_const.sub continuous_fst)).rexp

theorem tilted_deriv (h : Profile X) (r s u : ℝ) (z : Species.Phase) :
    HasDerivAt (fun t => tilted r s X t z) (change r s X u z) u := by
  have a := (((hasDerivAt_id' u).const_sub s).const_mul (-decay r z.2)).exp
  have b := ((h.time z).differentiable (by simp) u).hasDerivAt
  convert a.mul b using 1
  · rfl
  unfold change tilt
  ring

theorem outside {f : Space → ℝ} {p : Space} (off : ∀ v, ‖v‖ < r → f v = 0)
    (y : ‖p‖ < r) : Bath.AngleTest.lap f p = 0 := by
  have e (i : Fin 3) : Bath.AngleTest.curve f i p = (fun _ => 0) := by
    ext a
    refine off _ ?_
    change ‖Kernel.axisRotation i a p‖ < r
    rwa [LinearIsometryEquiv.norm_map]
  simp [Bath.AngleTest.lap,e]

end Trial

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
