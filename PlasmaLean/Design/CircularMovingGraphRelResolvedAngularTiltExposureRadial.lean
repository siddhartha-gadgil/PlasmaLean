/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureAdd

/-! # Smooth radial coefficients and angular power packets -/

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


open Bath.AngleTest
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Mild.Pulse.Retarded.Tilt
variable {X Y : ℝ → Species.Phase → ℝ}

structure Radial (X : ℝ → Species.Phase → ℝ) : Prop extends Profile X where
  constant : ∀ t x i p p', ‖p‖ = ‖p'‖ → X t (x,i,p) = X t (x,i,p')

def packet (X : ℝ → Species.Phase → ℝ) (b : Space) (n : ℕ)
    (s : ℝ) (z : Species.Phase) := X s z * ⟪z.2.2,b⟫^n

theorem Profile.packet (h : Profile X) (b : Space) (n : ℕ) :
    Profile (Exposure.packet X b n) := by
  refine h.mul (Y:=fun _ z => ⟪z.2.2,b⟫^n) ?_
  intro i
  exact ((linear_smooth b).comp (contDiff_snd.comp contDiff_snd)).pow _

theorem Trial.packet (h : Trial X) (b : Space) (n : ℕ) :
    Trial (Exposure.packet X b n) :=
  ⟨h.toProfile.packet b n,fun z => by rw [Exposure.packet,h.init,zero_mul]⟩

def primitive (X : ℝ → Species.Phase → ℝ) (t : ℝ) (z : Species.Phase) :=
  ∫ s in (0:ℝ)..t, X s z

theorem primitive_eq (t : ℝ) (z : Species.Phase) :
    primitive X t z = t * ∫ s in Ioc (0:ℝ) 1, X (t*s) z := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  by_cases e : t = 0
  · simp [e,primitive]
  rw [intervalIntegral.integral_comp_mul_left (fun s => X s z) e,
    mul_zero,mul_one,smul_eq_mul,mul_inv_cancel_left₀ e]
  rfl

theorem Radial.primitive (h : Radial X) : Radial (Exposure.primitive X) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    let f (p : ℝ × Space × Space) (s : ℝ) := X (p.1*s) (p.2.1,i,p.2.2)
    have c : ContDiff ℝ ∞ (Function.uncurry f) :=
      (h.smooth i).comp (show ContDiff ℝ ∞ (fun p : (ℝ × Space × Space) × ℝ =>
        (p.1.1*p.2,p.1.2)) by fun_prop)
    simp_rw [primitive_eq]
    exact contDiff_fst.mul (ContDiff.parametric_integral (f:=f) (μ:=volume) isCompact_Icc
      Ioc_subset_Icc_self measure_Ioc_lt_top.ne c)
  · obtain ⟨A,a,r,u,w⟩ := h.support
    refine ⟨A,a,r,u,fun t z k => ?_⟩
    by_contra e
    have b : ∀ s, X s z = 0 := fun s => by_contra (fun n => e (w s z n))
    exact k (by simp [Exposure.primitive,b])
  intro t x i p p' e
  simp only [Exposure.primitive,h.constant _ _ _ _ _ e]


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
