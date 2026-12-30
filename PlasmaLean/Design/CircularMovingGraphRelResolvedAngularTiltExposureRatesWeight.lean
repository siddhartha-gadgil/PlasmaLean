/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRates

/-! # Smooth weights for the finite and infinite rate equations -/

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

open Rel.Mild.Pulse.Retarded.Tilt
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic

variable (κ : Fin 6 → ℝ)
def weight (d : ℝ) (z : Species.Phase) :=
  κ z.2.1 / (Real.sqrt (square d z.2.2))^3

theorem weight_eq {d : ℝ} (h : 0 < d) (z : Species.Phase) (u : d ≤ ‖z.2.2‖) :
    weight κ d z = κ z.2.1 / ‖z.2.2‖^3 := by
  have k := (one_le_div (pow_pos h 2)).mpr (pow_le_pow_left₀ h.le u 2)
  rw [weight,square,Real.smoothTransition.one_of_one_le k,sub_self,add_zero,
    Real.sqrt_sq (norm_nonneg _)]

theorem weight_smooth (d : ℝ) (x : Space) (i : Fin 6) :
    ContDiff ℝ ∞ (fun p => weight κ d (x,i,p)) := by
  have c : ContDiff ℝ ∞ (fun p : Space => ‖p‖^2) := by
    simp only [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  have u : ContDiff ℝ ∞ (square d) :=
    c.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp (c.div_const _)))
  exact (contDiff_const (c:=κ i)).div ((u.sqrt (fun p => (square_pos d p).ne')).pow 3)
    (fun p => pow_ne_zero _ (Real.sqrt_pos.mpr (square_pos _ _)).ne')

def growth (a d : ℝ) (t : ℝ) (z : Species.Phase) :=
  Real.exp (a * weight κ d z * t)

theorem grow (h : Radial X) (a d : ℝ) : Radial (X * growth κ a d) := by
  refine ⟨h.toProfile.mul (Y:=growth κ a d) (fun i => ?_),?_⟩
  · exact ((contDiff_const.mul ((weight_smooth κ d 0 i).comp
      (contDiff_snd.comp contDiff_snd))).mul contDiff_fst).exp
  intro t x i p p' e
  simp only [Pi.mul_apply,growth,h.constant _ _ _ _ _ e,weight,square,e]

theorem times (h : Radial X) (d : ℝ) (n : ℕ) (b : Space) :
    Radial (fun t z => X t z * (weight κ d z * lower n b z.2.2)) := by
  refine ⟨h.toProfile.mul (Y:=fun _ z => weight κ d z * lower n b z.2.2) (fun i => ?_),?_⟩
  · have c : ContDiff ℝ ∞ (fun z : ℝ × Space × Space => lower n b z.2.2) := by
      simp only [lower,← real_inner_self_eq_norm_sq]
      exact contDiff_const.mul (((contDiff_snd.comp contDiff_snd).inner ℝ
        (contDiff_snd.comp contDiff_snd)).mul contDiff_const)
    exact ((weight_smooth κ d 0 i).comp (contDiff_snd.comp contDiff_snd)).mul c
  intro t x i p p' e
  simp only [h.constant _ _ _ _ _ e,weight,square,lower,e]

theorem power_smooth (d : ℝ) :
    ContDiff ℝ ∞ (fun p => Real.sqrt (square d p)^3) := by
  have c : ContDiff ℝ ∞ (fun p : Space => ‖p‖^2) := by
    simp only [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  have u : ContDiff ℝ ∞ (square d) :=
    c.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp (c.div_const _)))
  exact (u.sqrt (fun p => (square_pos d p).ne')).pow 3

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
