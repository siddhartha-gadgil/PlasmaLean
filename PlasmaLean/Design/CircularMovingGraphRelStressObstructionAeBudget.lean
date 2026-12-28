/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeScale

/-! # Interval flux of a normalized probe costs one radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D O U W : Set Space} {z X : Space} {M h δ : ℝ} {g : Space → ℝ}

variable {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

/-- The rescaled flux signal retains an integral bound proportional
to the physical radius. The spatial Jacobian cancels exactly. -/
theorem scaled_cost (o : IsOpen W) (b : Balance W 10 M ρ S J)
    (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (s : tsupport g ⊆ ball (0:Space) 1) (n : ∀ x, 0 ≤ g x)
    (p : 0 < h) (q : ball z h ⊆ W) :
    let F (t : ℝ) := ∫ y, fderiv ℝ g y (J t (z+h • y))
    Measurable F ∧ IntervalIntegrable F volume 0 10 ∧
      ∀ a ∈ Icc (0:ℝ) 10, ∀ y ∈ Icc (0:ℝ) 10, a < y →
        (∫ t in a..y, F t) ≤ 12 * (h * (∫ x, g x) * M) := by
  intro F
  obtain ⟨G,u,v,w,f,e,d⟩ := scaled_probe c k s n z p
  obtain ⟨m,j,r⟩ := (blow_up z p).2
  have t : F = fun a => m * testFlux G J a := by
    funext a
    rw [testFlux,← r]
    simp only [d,F]
  rw [t]
  have mJ : StronglyMeasurable (testFlux G J) := by
    have a := b.current
    have du := u.continuous_fderiv (by simp)
    have y : Measurable (fun x : ℝ × Space =>
        fderiv ℝ G x.2 (Function.uncurry J x)) := by fun_prop
    exact y.stronglyMeasurable.integral_prod_right
  refine ⟨measurable_const.mul mJ.measurable,((b.weak G u v (w.trans q)).1.const_mul m),?_⟩
  intro a ha y hy l
  have j' : 0 ≤ ∫ x, g x := integral_nonneg n
  have g' : m * (∫ x, G x) = h * (∫ x, g x) := by
    rw [← r,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ e)
  rw [intervalIntegral.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (upper o b ha hy l u v (w.trans q) f) j.le).trans
  rw [mul_left_comm m,← mul_assoc m,g']
  exact mul_le_mul_of_nonneg_right (by linarith only [ha.1,hy.2])
    (mul_nonneg (mul_nonneg p.le j') b.pos)

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
