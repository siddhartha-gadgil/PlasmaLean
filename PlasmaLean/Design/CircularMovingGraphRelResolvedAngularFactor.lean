/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTransverse

/-! # A scalar radial scattering multiplier independent of stress and current direction -/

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

variable {D : Matched.Seed} {j y : Space} {m l a : ℝ}



def radialTest (D : Matched.Seed) (m l : ℝ) (j y : Space) :=
  D.packet.f (l⁻¹ • y) * ⟪j,y⟫^2 / (‖y‖^3 * Collision.H m y)

def radialMultiplier (D : Matched.Seed) (m l : ℝ) :=
  ∫ y, radialTest D m l (Layer.axis 0) y

theorem radial_test (g : Invariant D.packet.f) (m l : ℝ) (j : Space) :
    (∫ y, radialTest D m l j y) = ‖j‖^2 * radialMultiplier D m l := by
  let e := Layer.axis 0
  let R := (ℝ ∙ (j - ‖j‖ • e))ᗮ.reflection
  have k : R j = ‖j‖ • e := Submodule.reflection_sub
    (by rw [norm_smul,Layer.unit_axis,Real.norm_of_nonneg (norm_nonneg _),mul_one])
  have t (y : Space) : radialTest D m l j y =
      ‖j‖^2 * radialTest D m l e (R y) := by
    have q := g (l⁻¹ • R y) (l⁻¹ • y) (by rw [norm_smul,norm_smul,R.norm_map])
    have h := R.inner_map_map j y
    rw [k,real_inner_smul_left] at h
    simp only [radialTest,q,R.norm_map,Collision.H,← h]
    ring
  rw [radialMultiplier,← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (radialTest D m l (Layer.axis 0)),← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall t)

theorem drag_exact (g : Invariant D.packet.f)
    (h : Integrable (drag D a l m j)) :
    (∫ y, drag D a l m j y) = (a * radialMultiplier D m l) • j := by
  by_cases k : j = 0
  · simp [k,drag]
  obtain ⟨r,e⟩ := drag_parallel g h
  have t : r * ‖j‖^2 = (a * radialMultiplier D m l) * ‖j‖^2 := by
    rw [show r * ‖j‖^2 = ⟪j,r • j⟫ by rw [real_inner_smul_right,real_inner_self_eq_norm_sq],
      e,← integral_inner h,
      show a * radialMultiplier D m l * ‖j‖^2 =
        a * (‖j‖^2 * radialMultiplier D m l) by ring,
      ← radial_test g m l j,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [drag,real_inner_smul_right,radialTest]
    ring
  rw [← e,mul_right_cancel₀ (by positivity : ‖j‖^2 ≠ 0) t]

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
