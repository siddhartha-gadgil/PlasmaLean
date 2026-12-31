/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumChange

/-! # Free angular response of the leading and auxiliary packet pair -/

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
namespace Spectrum

variable {a : Spectrum} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
    {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

variable {r : ℝ}

def radial (a : Spectrum) (r u : ℝ) (i : Fin 6) (p : Space) :=
  a.tilt r u (i,p) * (a.k i / (max r ‖p‖)^3)

theorem radial_cont (a : Spectrum) (b : 0 < r) (u : ℝ) (i : Fin 6) :
    Continuous (a.radial r u i) := by
  have p (x : Space) : (max r ‖x‖)^3 ≠ 0 := (pow_pos (b.trans_le (le_max_left ..)) _).ne'
  have k : Continuous (fun x : Space => (max r ‖x‖)^3) :=
    (continuous_const.max continuous_id.norm).pow 3
  change Continuous (fun x : Space => a.keepMask i * Real.exp (-(2*a.k i/(max r ‖x‖)^3)*u) *
    (a.k i / (max r ‖x‖)^3))
  exact (continuous_const.mul (((continuous_const.div k p).neg.mul continuous_const).rexp)).mul
    (continuous_const.div k p)

private theorem multiplier (u d a b x l : ℝ) :
    u * (d + 2*a/b*x) - u*(d - a/b*l) = u * (a/b) * (l + 2*x) := by
  ring

theorem Pair.residual_slot (h : a.Pair X Y)
    (d : ∀ t z, X t z ≠ 0 → r ≤ ‖z.2.2‖) (s t : ℝ) (x : Space) (i : Fin 6) (p : Space) :
    (a.change r s X t - a.tilted r s (a.rhs X Y) t) (x,i,p) =
      a.radial r (s-t) i p *
        (Bath.AngleTest.lap (fun u => X t (x,i,u)) p + 2*X t (x,i,p)) := by
  by_cases l : i ∈ a.lost
  · simp [change,tilted,Spectrum.radial,tilt,keepMask,l]
  have off := h.off i l t x
  have z : generator 1 (Y t) (x,i,p) = 0 := by
    unfold generator
    rw [Trial.outside (f:=fun u => Y t (x,i,u)) (r:=‖p‖+1) (fun v _ => off v)
      (show ‖p‖ < ‖p‖+1 by linarith),mul_zero]
  simp only [Pi.sub_apply,change,tilted,rhs,z,sub_zero]
  simp only [generator,Spectrum.radial,trialDecay]
  by_cases b : r ≤ ‖p‖
  · rw [max_eq_right b]
    exact multiplier _ _ _ _ _ _
  have o (v : Space) (e : ‖v‖ < r) : X t (x,i,v) = 0 :=
    Classical.byContradiction fun j => e.not_ge (d t (x,i,v) j)
  rw [Trial.outside (f:=fun u => X t (x,i,u)) o (lt_of_not_ge b),o p (lt_of_not_ge b)]
  simp only [mul_zero,add_zero,sub_zero,sub_self]

theorem Pair.residual (h : a.Pair X Y) (k : Profile (a.rhs X Y))
    (d : ∀ t z, X t z ≠ 0 → r ≤ ‖z.2.2‖)
    (p : 0 < r) (q L s t : ℝ) :
    current q L (pack (a.change r s X t)) =
      current q L (pack (a.tilted r s (a.rhs X Y) t)) := by
  have u := a.change_mem h.lead.toProfile p s t
  have v := a.weight_mem k p s t
  rw [← sub_eq_zero,← map_sub,pack_sub u v]
  exact Rates.cancel q L (u.sub v) h.lead.toProfile t (a.radial_cont p (s-t))
    (fun _ _ _ => by simp [Spectrum.radial,tilt,trialDecay]) (h.residual_slot d s t)

theorem Pair.endpoint (h : a.Pair X Y) (p : 0 < r) (q L s : ℝ) :
    current q L (pack (a.tilted r s X s)) = current q L (pack (X s)) := by
  have u := Trial.profile_mem h.lead.toProfile s
  have v := a.weight_mem h.lead.toProfile p s s
  symm
  rw [← sub_eq_zero,← map_sub,pack_sub u v]
  apply Rates.cancel (w:=fun i _ => if i ∈ a.lost then (1:ℝ)/2 else 0) q L (u.sub v)
    h.lead.toProfile s (fun _ => continuous_const) (fun _ _ _ => rfl)
  intro x i z
  by_cases l : i ∈ a.lost
  · have A (j : Fin 3) : Bath.AngleTest.curve (fun y => X s (x,i,y)) j z =
        fun _ => X s (x,i,z) := by
      funext t
      exact h.radial i l s x _ _ ((Kernel.axisRotation j t).norm_map z)
    have D : Bath.AngleTest.lap (fun y => X s (x,i,y)) z = 0 := by
      simp [Bath.AngleTest.lap,A]
    simp [tilted,tilt,keepMask,l,D]
  simp [tilted,tilt,keepMask,l]

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
