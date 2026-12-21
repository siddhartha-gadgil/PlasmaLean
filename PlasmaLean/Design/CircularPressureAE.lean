/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCriticalExpansion

/-! # Pressure balance almost everywhere at any positive field amplitude -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {R z : ℝ → ℝ → ℝ} {ι : ℝ}

/-- The representative O records only values on the torus. Neither differentiability
of O nor any field equation in the exterior volume is claimed. -/
theorem IrrationalTorus.pressure_ae (h : IrrationalTorus p R z ι) (hh : IsHarmonic p)
    {L μ pi po : ℝ} (hl : 0 < L) (hp : 0 < μ) (jump : po < pi) :
    let K := torusMap R z
    let B := fun q => L • target p (K q)
    let t := μ*(pi-po)
    let m := criticalPeriod (pressureMetric K B t)
    L*(4*π) < m ∧ (∀ Y l, ExactPressureTrace K B Y t l → l = m) ∧
    ∃ (O : Space → Space) (F : ℝ × ℝ → ℝ) (C : NNReal),
      LipschitzWith C F ∧ (∀ x u, F (x+2*π,u) = F (x,u)) ∧
      (∀ x u, F (x,u+2*π) = F (x,u)+m) ∧
      (∀ q, O (K q) = surfaceGrad K F q ∧ O (K q) ∈ range (fderiv ℝ K q)) ∧
      (∀ u, IntervalIntegrable (fun x =>
        ⟪O (poloidalLoop R z u x),deriv (poloidalLoop R z u) x⟫) volume (-π) π) ∧
      (∀ᵐ u : ℝ, loopCurrent μ O R z u = 0) ∧
      (∀ᵐ q ∂volume.prod volume, DifferentiableAt ℝ F q ∧
        pi + ‖B q‖^2/(2*μ) = po + ‖O (K q)‖^2/(2*μ)) := by
  intro K B t m
  have emb := h.2.2.2.2.1
  have b : TraceForm K B 1 (L*(4*π)) := (h.seed_form hh).smul L
  have pos : 0 < t := mul_pos hp (sub_pos.mpr jump)
  have fit : LipschitzTrace K B t m := (b.critical emb pos.le).2.2.1
  obtain ⟨F,C,lip,_,fx,ft,gx,gt,tan,dual,pol,_,law⟩ := fit
  obtain ⟨O,tr⟩ := ambient_trace emb gx gt
  refine ⟨b.critical_gt emb pos (by positivity),fun _ _ y => y.critical emb b pos,
    O,F,C,lip,fx,ft,fun q => ⟨tr q,(tr q).symm ▸ tan q⟩,?_⟩
  have eq (u : ℝ) : (fun x => ⟪O (poloidalLoop R z u x),deriv (poloidalLoop R z u) x⟫) =
      fun x => fderiv ℝ F (x,u) (1,0) := by
    funext x
    have d : HasDerivAt (fun v => (v,u)) (1,0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x u)
    have dk : HasDerivAt (torusMap R z ∘ fun v => (v,u))
        (fderiv ℝ K (x,u) (1,0)) x :=
      ((emb.contDiff_torusMap.differentiable (by norm_num) (x,u)).hasFDerivAt).comp_hasDerivAt x d
    change HasDerivAt (poloidalLoop R z u) _ x at dk
    rw [dk.deriv,← dual,← tr]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro u
    rw [eq]
    apply (intervalIntegrable_const (c := (C:ℝ)*‖((1,0) : ℝ × ℝ)‖)).mono_fun
    · have ev := (ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).continuous.measurable
      exact (ev.comp ((measurable_fderiv ℝ F).comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    · apply Eventually.of_forall
      intro x
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ (C:ℝ)*‖((1,0) : ℝ × ℝ)‖)]
      exact ((fderiv ℝ F (x,u)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ lip) (norm_nonneg _))
  · filter_upwards [pol] with u hu
    unfold loopCurrent poloidalCirculation lineIntegral
    rw [eq,hu,zero_div]
  · filter_upwards [law] with q data
    refine ⟨data.1,?_⟩
    rw [show O (K q) = _ from tr q]
    have a := data.2
    unfold t at a
    field_simp
    linarith

end PlasmaLean.Circular.Construction.Flow
