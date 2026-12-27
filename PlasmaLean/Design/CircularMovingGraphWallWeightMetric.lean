/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallWeightCurl
public import PlasmaLean.Design.CircularMovingGraphOrientation
public import PlasmaLean.Design.CircularMovingGraphWallFrozenLocal

/-! # Weighted minimization and linear response in a fixed conducting wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


namespace WallVacuum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →ₗ[ℝ] (Space → Space)) {L : Set Space} (t : X) (D : Set Space)

def FluxWeight (W : ShellL2 D →L[ℝ] ShellL2 D) : Prop :=
  ∀ v : ShellL2 D, ⇑(W v) =ᵐ[volume.restrict D] fun x =>
    (jac F t x).det⁻¹ • (jac F t x).adjoint (jac F t x (v x))

theorem FluxWeight.symmetric {W : ShellL2 D →L[ℝ] ShellL2 D} (h : FluxWeight F t D W)
    (v w : ShellL2 D) : ⟪W v,w⟫ = ⟪W w,v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h v,h w] with x a b
  rw [a,b,real_inner_smul_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,real_inner_comm]

private theorem inverse_weight {A : ShapeCoefficient}
    (eq : ∀ x, A x = metric F t x)
    (reg : ∀ x, (jac F t x).IsInvertible ∧ 0 < (jac F t x).det)
    (inv : (multiplier D A).IsInvertible) :
    FluxWeight F t D (multiplier D A).inverse := by
  intro v
  have a := multiplier_apply A ((multiplier D A).inverse v)
  rw [inv.self_apply_inverse] at a
  filter_upwards [a] with x hx
  let J := jac F t x
  obtain ⟨i,p⟩ := reg x
  have adj (w : Space) : J.adjoint (J.inverse.adjoint w) = w := by
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
      i.inverse_apply_self]
  let y := ((multiplier D A).inverse v) x
  rw [eq,metric,abs_of_pos p] at hx
  change y = J.det⁻¹ • J.adjoint (J (v x))
  change v x = J.det • J.inverse (J.inverse.adjoint y) at hx
  rw [hx,map_smul,i.self_apply_inverse,map_smul,adj,inv_smul_smul₀ p.ne']

open scoped ShapeCoefficient

theorem weights (cp : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => F p.1 p.2))
    (fix : ∀ t x, x ∉ L → F t x = 0) :
    ∃ (W : ℝ → ShellL2 D →L[ℝ] ShellL2 D) (T : ShellL2 D →L[ℝ] ShellL2 D),
      W 0 = ContinuousLinearMap.id ℝ _ ∧ HasDerivAt W T 0 ∧
      (∀ᶠ r in 𝓝 (0:ℝ), FluxWeight F (r • t) D (W r)) ∧
      ∀ b : ShellL2 D, ⇑(T b) =ᵐ[volume.restrict D] fun x => -firstVariation (F t) x (b x) := by
  obtain ⟨A,c,eq⟩ := graph_metric F cp sm fix
  let J := fun r : ℝ => multiplier D (A (r • t))
  have j : J 0 = ContinuousLinearMap.id ℝ _ := by
    ext1 u
    apply Lp.ext
    unfold J
    rw [zero_smul]
    filter_upwards [multiplier_apply (A 0) u] with x hx
    rw [hx,eq.self_of_nhds,metric_zero]
    rfl
  have i : (J 0).IsInvertible := by rw [j]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have path : HasDerivAt (fun r : ℝ => r • t) t 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const t
  have d : HasDerivAt (fun r : ℝ => A (r • t)) (fderiv ℝ A 0 t) 0 := by
    have a : HasFDerivAt A (fderiv ℝ A 0) ((0:ℝ) • t) := by
      rw [zero_smul]
      exact (c.differentiableAt one_ne_zero).hasFDerivAt
    exact a.comp_hasDerivAt 0 path
  have h : HasDerivAt J (multiplier D (fderiv ℝ A 0 t)) 0 :=
    (multiplier D).hasFDerivAt.comp_hasDerivAt 0 d
  refine ⟨fun r => (J r).inverse,-multiplier D (fderiv ℝ A 0 t),?_,?_,?_,?_⟩
  · simp only [j,ContinuousLinearMap.inverse_id]
  · simpa only [j,ContinuousLinearMap.inverse_id,ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp] using h.clm_inverse_of_completeSpace i
  · have lim : Tendsto (fun r : ℝ => r • t) (𝓝 0) (𝓝 (0:X)) := by
      simpa using path.continuousAt.tendsto
    filter_upwards [lim.eventually eq,lim.eventually (graph_orientation F cp sm fix),
      h.continuousAt.eventually i.eventually_nhds] with r a b e
    exact inverse_weight F _ D a b e
  intro b
  let v := multiplier D (fderiv ℝ A 0 t) b
  change ⇑(-v) =ᵐ[volume.restrict D] _
  filter_upwards [Lp.coeFn_neg v,multiplier_apply (fderiv ℝ A 0 t) b] with x hx ex
  change v x = _ at ex
  rw [hx,Pi.neg_apply,ex,metric_fderiv F sm c eq]

end WallVacuum

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
