/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticPotential

/-! # A single-valued scalar detecting the toroidal period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

open Real CoilControl.SmoothBoundary Fields.QSRank

variable {A b : ℝ → ℝ → ℝ} {g : AnglePoint → ℝ} {c : ℝ}

/-- A primitive with one additive period gives a single-valued
observable on the torus. Its oscillation detects the full period, and
its increments are dominated by those of the primitive. -/
theorem phase_detect (o : EmbeddedTorus A b)
    (cg : Continuous g) (pc : c ≠ 0)
    (px : ∀ q, g (q + (2*π,0)) = g q)
    (pt : ∀ q, g (q + (0,2*π)) = g q + c*(2*π)) :
    ∃ (f : Space → ℝ) (p : AnglePoint),
      |f (torusMap A b p) - f (torusMap A b 0)| = 2*|c| ∧
      ∀ u v, |f (torusMap A b u) - f (torusMap A b v)| ≤ |g u - g v| := by
  let h := fun q => (g q - g 0) / c
  have h₀ : h 0 = 0 := by simp [h]
  have h₁ (q) : h (q + (0,2*π)) = h q + 2*π := by
    dsimp only [h]
    rw [pt]
    field_simp
    ring
  obtain ⟨f,d⟩ := shell_descend (g:=fun q => c * cos (h q)) o
    (fun q => by dsimp only [h]; rw [px])
    (fun q => by dsimp only; rw [h₁,cos_add_two_pi])
  have ct : Continuous (fun t => h (0,t)) := by unfold h; fun_prop
  have v : h (0,(0:ℝ)) = 0 := h₀
  have w : h (0,2*π) = 2*π := by simpa only [zero_add,h₀] using h₁ 0
  obtain ⟨t,_,e⟩ := intermediate_value_Icc two_pi_pos.le ct.continuousOn
    (show π ∈ Icc (h (0,0)) (h (0,2*π)) by rw [v,w]; constructor <;> linarith [pi_pos])
  refine ⟨f,(0,t),?_,?_⟩
  · change h (0,t) = π at e
    rw [d,d,h₀,e,cos_pi,cos_zero]
    rw [show c * (-1) - c * 1 = -(2*c) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  intro u v
  rw [d,d,← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) (abs_nonneg _)).trans ?_
  rw [← abs_mul,show c * (h u - h v) = g u - g v by unfold h; field_simp; ring]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
