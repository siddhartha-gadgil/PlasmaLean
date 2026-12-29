/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalRate

/-! # Three deposition bounds with the density factor retained -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Kernel

variable {θ c q : ℝ} {u v : ℝ → Space → ℝ}
   (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01)
   (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)

include hc ht d in
theorem loss_density {t : ℝ} (h : t ∈ Icc (0:ℝ) 10) :
    spent (law ht) (law ht) q (kernel c θ) u v (incidentU θ) t ≤ 181*(q/4) := by
  have b (p) (z : kernel c θ p ≠ 0) := incident_bounds (by linarith [ht.1] : 0 < θ) z
  have i : Integrable (fun p => kernel c θ p * X θ p) ((law ht).prod (law ht)) := by
    have m : Measurable (X θ) := by unfold X energyAt; fun_prop
    refine Integrable.of_bound (d.kernel.mul m).aestronglyMeasurable (16.9*400)
      (ae_of_all _ (fun p => ?_))
    by_cases z : kernel c θ p = 0
    · simp [z]; norm_num
    obtain ⟨l,w,k⟩ := b p z
    rw [norm_mul,Real.norm_of_nonneg (d.range p).1,Real.norm_of_nonneg (by linarith : 0 ≤ X θ p)]
    exact mul_le_mul (d.range p).2 k (by linarith) (by norm_num)
  refine (power_le d (incident_measurable θ) (B := 400) (fun p z => ?_)
    (fun p z => ⟨(by norm_num : (0:ℝ) ≤ 7.99).trans (b p z).1,(b p z).2.1⟩) i h).trans ?_
  · obtain ⟨l,w,k⟩ := b p z
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ incidentU θ p)]
    exact w.trans k
  have e := (cut hc ht).2.2
  linarith only [mul_le_mul_of_nonneg_left e.le (show 0 ≤ q/4 by linarith [d.scale.1])]

end Kernel

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

theorem loss_scaled (h : t ∈ Icc 0 10) : z.control.r.loss t ≤ 0.4525*N := by
  exact (loss_density z.fit a.ht z.d h).trans_eq (by ring)

theorem power_scaled (h : t ∈ Icc 0 10) : z.control.r.power t ≤ 23.43*N := by
  obtain ⟨i,j,_⟩ := alpha_integrable z.fit a.ht
  have eq (p) : kernel c a.θ p * H a.θ p = kernel c a.θ p * ξ a.θ p + 3500 * kernel c a.θ p := by unfold ξ; ring
  have w : Integrable (fun p => kernel c a.θ p * H a.θ p) ((law a.ht).prod (law a.ht)) := by
    simp_rw [eq]
    exact j.add (i.const_mul _)
  have b (p) : ‖H a.θ p‖ ≤ 3900 := by
    rw [Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 3560).trans (H_range a.θ p).1)]
    exact (H_range a.θ p).2
  refine (power_le z.d (H_measurable a.θ) (fun p _ => b p) (fun p _ =>
    ⟨(by norm_num : (0:ℝ) ≤ 3560).trans (H_range a.θ p).1,le_rfl⟩) w h).trans ?_
  have p := (alpha_budget z.fit a.ht).1
  simp_rw [eq]
  rw [integral_add j (i.const_mul _),integral_const_mul]
  have d := z.rate_initial_scaled.2
  change eventRate _ _ _ _ _ _ _ < _ at d
  simp only [eventRate,z.d.init₁,z.d.init₂,mul_one] at d
  have g := mul_le_mul_of_nonneg_left p (show 0 ≤ 0.01*N/4 by linarith [z.density_positive])
  linarith only [g,d,z.density_positive]

theorem pressure_scaled (h : t ∈ Icc 0 10) : z.control.r.pressure t ≤ 23.43*N :=
  (z.control.r.bounds t h).2.2.1.trans (z.power_scaled h)

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
