/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentSupport

/-! # Derivatives of kernel translates in the normal coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column

open Mild.Pulse
open Average (V V_smooth)

def slideχ (χ : Space → ℝ) (z : ℝ) (x : Space) := χ (x + z • axis)

def lineW (m q : Fin 6 → ℝ) (σ : ℝ) (j : Fin 3) (t : ℝ) (χ : Space → ℝ) : Weight :=
  fun i p => χ (p.2.1 - (σ*(p.1-t)) • axis) * (q i * V (m i) p.2.2 j)

variable {m q : Fin 6 → ℝ} {σ t : ℝ} {j : Fin 3} {χ : Space → ℝ}

theorem slide_smooth (c : ContDiff ℝ 1 χ) (z : ℝ) : ContDiff ℝ 1 (slideχ χ z) :=
  c.comp (contDiff_id.add contDiff_const)

theorem slide_deriv (c : ContDiff ℝ 1 χ) (z : ℝ) (x : Space) :
    fderiv ℝ (slideχ χ z) x = fderiv ℝ χ (x + z • axis) := by
  have d := ((c.differentiable (by simp) (x + z • axis)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).add_const (z • axis)))
  exact d.fderiv

theorem line_cont (pm : ∀ i, 0 < m i) (c : ContDiff ℝ 1 χ) (i : Fin 6) :
    Continuous (lineW m q σ j t χ i) := by
  have v := (V_smooth (pm i)).continuous.comp (continuous_snd.snd :
    Continuous (fun z : ℝ × Point => z.2.2))
  exact (c.continuous.comp (by fun_prop :
    Continuous (fun z : ℝ × Point => z.2.1 - (σ*(z.1-t)) • axis))).mul
      (continuous_const.mul ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp v))

theorem line_point (c : ContDiff ℝ 1 χ) (z : ℝ) (i : Fin 6) (p : ℝ × Point) :
    HasDerivAt (fun y => lineW m q σ j t (slideχ χ y) i p)
      (gradientW m q σ j t (slideχ χ z) i p) z := by
  let x := p.2.1 - (σ*(p.1-t)) • axis
  have s : HasDerivAt (fun y : ℝ => x + y • axis) axis z := by
    simpa using ((hasDerivAt_id' z).smul_const axis).const_add x
  rw [gradientW,slide_deriv c]
  exact (((c.differentiable (by simp) (x + z • axis)).hasFDerivAt.comp_hasDerivAt z
    s).mul_const _)

theorem slide_bound (pm : ∀ i, 0 < m i) (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) :
    ∃ C : ℝ, ∀ z i p, ‖gradientW m q σ j t (slideχ χ z) i p‖ ≤ C := by
  obtain ⟨b,w⟩ := (k.fderiv ℝ).exists_bound_of_continuous (c.continuous_fderiv one_ne_zero)
  refine ⟨b * ‖q‖,fun z i p => ?_⟩
  rw [gradientW,slide_deriv c,norm_mul,norm_mul]
  refine mul_le_mul ?_ ?_ (by positivity) ((norm_nonneg _).trans (w 0))
  · exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [axis_norm,mul_one];apply w)
  exact (mul_le_mul (norm_le_pi_norm q i) ((PiLp.norm_apply_le _ j).trans
    (Pulse.Retarded.sublight (pm i) _).le) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
