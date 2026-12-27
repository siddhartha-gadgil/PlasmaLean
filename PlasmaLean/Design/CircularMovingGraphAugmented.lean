/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphFlightStep
public import PlasmaLean.Design.CircularMovingGraphJointODE
public import PlasmaLean.Design.CircularGlobalODE
public import PlasmaLean.Theory.Fields.FieldDerivative

/-! # Global Lorentz trajectories with the modal voltage included in the state -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q M N : ℝ}

/-- A fixed modal voltage and the physical Lorentz vector field. -/
def force (B : Space → Space) (ψ : Space → V) (k : ℝ) (z : V) (y : PhasePoint) : PhasePoint :=
  (y.2, k • (cross y.2 (B y.1) - (fderiv ℝ ψ y.1).adjoint z))

def augmented (B : Space → Space) (ψ : Space → V) (k : ℝ) (y : V × PhasePoint) :=
  ((0 : V),force B ψ k y.1 y.2)

theorem augmented_smooth (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ) (k : ℝ) :
    ContDiff ℝ 1 (augmented B ψ k) := by
  have adj : ContDiff ℝ 1 (fun x => (fderiv ℝ ψ x).adjoint) := by
    let A : (Space →L[ℝ] V) ≃ₗᵢ[ℝ] (V →L[ℝ] Space) := ContinuousLinearMap.adjoint
    exact A.contDiff.comp (s.fderiv_right (by norm_num))
  have r : ContDiff ℝ 1 (fun y : V × PhasePoint => cross y.2.2 (B y.2.1)) :=
    (crossBilinear.contDiff.comp contDiff_snd.snd).clm_apply (c.comp contDiff_snd.fst)
  exact contDiff_const.prodMk (contDiff_snd.snd.prodMk ((contDiff_const (c := k)).smul
    (r.sub ((adj.comp contDiff_snd.fst).clm_apply contDiff_fst))))

theorem augmented_growth (b : ∀ x, ‖B x‖ ≤ M) (e : ∀ x, ‖fderiv ℝ ψ x‖ ≤ N)
    (k : ℝ) (y : V × PhasePoint) :
    ‖augmented B ψ k y‖ ≤ (1 + ‖k‖ * (M + N)) * ‖y‖ + 0 := by
  have pm := (norm_nonneg _).trans (b 0)
  have pn := (norm_nonneg _).trans (e 0)
  have v : ‖y.2.2‖ ≤ ‖y‖ := (norm_snd_le y.2).trans (norm_snd_le y)
  have h : ‖cross y.2.2 (B y.2.1)‖ ≤ ‖y‖ * M :=
    (norm_cross_le _ _).trans (mul_le_mul v (b _) (norm_nonneg _) (norm_nonneg _))
  have g : ‖(fderiv ℝ ψ y.2.1).adjoint y.1‖ ≤ N * ‖y‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul (e _) (norm_fst_le y) (norm_nonneg _) pn
  unfold augmented force
  rw [Prod.norm_def,Prod.norm_def,norm_zero,norm_smul]
  refine max_le (by positivity) (max_le ?_ ?_)
  · exact v.trans (by nlinarith [mul_nonneg (show 0 ≤ ‖k‖ * (M+N) by positivity) (norm_nonneg y)])
  · refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h g))
      (norm_nonneg k)).trans ?_
    linarith [norm_nonneg y]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath
