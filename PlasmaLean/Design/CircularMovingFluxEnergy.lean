/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOperatorDecay

/-! # Flux control by the energy of arbitrary scalar extensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Fields MeasureTheory Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum Fields.QSRank
open scoped RealInnerProductSpace

variable {D U : Set Space} {u : Space → ℝ}

private theorem gradient_cont (cu : ContDiff ℝ 1 u) : Continuous (gradient u) :=
  (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (cu.continuous_fderiv one_ne_zero)

private theorem eval_inner {μ : Measure Space} {v w : Space → Space}
    (mv : MemLp v 2 μ) (mw : MemLp w 2 μ) :
    ⟪mv.toLp v, mw.toLp w⟫ = ∫ x, ⟪v x,w x⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mv.coeFn_toLp,mw.coeFn_toLp] with x hx hy
  rw [hx,hy]

private theorem flux_div_bound (a : HarmonicSide D) (cu : ContDiff ℝ 1 u)
    (meas : MeasurableSet U) (sub : U ⊆ D)
    (mu : MemLp (gradient u) 2 (volume.restrict U))
    (ma : MemLp a.Y 2 (volume.restrict U)) :
    (∫ x in U, fieldDiv (u • a.Y) x)^2 ≤
      (∫ x in U, ‖gradient u x‖^2) * (∫ x in U, ‖a.Y x‖^2) := by
  have e : EqOn (fieldDiv (u • a.Y)) (fun x => ⟪gradient u x,a.Y x⟫) U := by
    intro x hx
    change fieldDiv (fun y => u y • a.Y y) x = _
    rw [fieldDiv_smul (cu.differentiable one_ne_zero x)
      (a.cy.differentiable one_ne_zero x),a.harm x (sub hx),mul_zero,add_zero,
      QSRank.along]
    exact inner_gradient_left.symm
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
    (mu.toLp _) (ma.toLp _)) 2
  rw [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    eval_inner mu ma,eval_inner mu mu,eval_inner ma ma] at h
  simp only [real_inner_self_eq_norm_sq] at h
  rw [setIntegral_congr_fun meas e]
  exact h

private theorem bounded_flux_div (a : HarmonicSide D) (cu : ContDiff ℝ 1 u)
    (meas : MeasurableSet U) (sub : U ⊆ D)
    {K : Set Space} (ck : IsCompact K) (inc : U ⊆ K) :
    (∫ x in U, fieldDiv (u • a.Y) x)^2 ≤
      (∫ x in U, ‖gradient u x‖^2) * (∫ x in U, ‖a.Y x‖^2) := by
  have m {f : Space → Space} (c : Continuous f) : MemLp f 2 (volume.restrict U) :=
    (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).2
      ((c.norm.pow 2).continuousOn.integrableOn_compact ck |>.mono_set inc)
  exact flux_div_bound a cu meas sub (m (gradient_cont cu)) (m a.cy.continuous)

theorem test_flux (i : CurvedFace) (a : HarmonicSide D) (cu : ContDiff ℝ 1 u) :
    (∫ q, flux i (u • a.Y) q ∂cellMeasure) = cell ((u ∘ i.toTestFace.map) * flux i a.Y) := by
  have c : Continuous ((u ∘ i.toTestFace.map) * flux i a.Y) :=
    (cu.continuous.comp i.ak.continuous).mul (flux_cont i a.cy.continuous)
  rw [cell_eq c]
  apply integral_congr_ae
  filter_upwards with q
  simp only [flux,Pi.mul_apply,Function.comp_apply,
    show (u • a.Y) (i.toTestFace.map q) = u (i.toTestFace.map q) • a.Y (i.toTestFace.map q) from rfl,
    real_inner_smul_left]
  ring

theorem core_flux_energy (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (a : HarmonicSide (closure (core i.R i.z))) (cu : ContDiff ℝ 1 u) :
    (cell ((u ∘ i.toTestFace.map) * flux i a.Y))^2 ≤
      (∫ x in core i.R i.z, ‖gradient u x‖^2) * (∫ x in core i.R i.z, ‖a.Y x‖^2) := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have h := bounded_flux_div a cu op.measurableSet subset_closure ci subset_closure
  rw [core_gauss i oi axis ci (show ContDiff ℝ 1 (u • a.Y) from cu.smul a.cy),
    test_flux i a cu,neg_sq] at h
  exact h

theorem exterior_flux_energy (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (a : HarmonicSide (core i.R i.z)ᶜ) (ma : MemLp a.Y 2 (volume.restrict (core i.R i.z)ᶜ))
    (cu : ContDiff ℝ 1 u) (ku : HasCompactSupport u) :
    (cell ((u ∘ i.toTestFace.map) * flux i a.Y))^2 ≤
      (∫ x in (core i.R i.z)ᶜ, ‖gradient u x‖^2) * (∫ x in (core i.R i.z)ᶜ, ‖a.Y x‖^2) := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have kg : HasCompactSupport (gradient u) :=
    (ku.fderiv ℝ).comp_left (show (InnerProductSpace.toDual ℝ Space).symm 0 = 0 by simp)
  have h := flux_div_bound a cu op.measurableSet.compl (Set.Subset.refl _)
    ((gradient_cont cu).memLp_of_hasCompactSupport kg) ma
  rw [exterior_gauss i oi axis ci (show ContDiff ℝ 1 (u • a.Y) from cu.smul a.cy)
      ku.smul_right,test_flux i a cu] at h
  exact h

theorem shell_flux_energy (i o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (a : HarmonicSide (closure (core o.R o.z) \ core i.R i.z)) (cu : ContDiff ℝ 1 u) :
    (cell ((u ∘ i.toTestFace.map) * flux i a.Y) - cell ((u ∘ o.toTestFace.map) * flux o a.Y))^2 ≤
      (∫ x in core o.R o.z \ core i.R i.z, ‖gradient u x‖^2) *
      (∫ x in core o.R o.z \ core i.R i.z, ‖a.Y x‖^2) := by
  have op (j : CurvedFace) : IsOpen (core j.R j.z) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have sub : core o.R o.z \ core i.R i.z ⊆ closure (core o.R o.z) \ core i.R i.z :=
    fun _ hx => ⟨subset_closure hx.1,hx.2⟩
  have h := bounded_flux_div a cu ((op o).measurableSet.diff (op i).measurableSet)
    sub co (fun _ hx => subset_closure hx.1)
  rw [shell_gauss i o oi oo ci co axis nest (show ContDiff ℝ 1 (u • a.Y) from cu.smul a.cy),
    test_flux i a cu,test_flux o a cu] at h
  exact h

theorem shell_inner_flux_energy (i o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (a : HarmonicSide (closure (core o.R o.z) \ core i.R i.z)) (cu : ContDiff ℝ 1 u)
    (zero : ∀ q, u (o.toTestFace.map q) = 0) :
    (cell ((u ∘ i.toTestFace.map) * flux i a.Y))^2 ≤
      (∫ x in core o.R o.z \ core i.R i.z, ‖gradient u x‖^2) *
      (∫ x in core o.R o.z \ core i.R i.z, ‖a.Y x‖^2) := by
  have h := shell_flux_energy i o oi oo axis ci co nest a cu
  have z : u ∘ o.toTestFace.map = 0 := funext zero
  simpa [z,cell] using h

theorem shell_outer_flux_energy (i o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (a : HarmonicSide (closure (core o.R o.z) \ core i.R i.z)) (cu : ContDiff ℝ 1 u)
    (zero : ∀ q, u (i.toTestFace.map q) = 0) :
    (cell ((u ∘ o.toTestFace.map) * flux o a.Y))^2 ≤
      (∫ x in core o.R o.z \ core i.R i.z, ‖gradient u x‖^2) *
      (∫ x in core o.R o.z \ core i.R i.z, ‖a.Y x‖^2) := by
  have h := shell_flux_energy i o oi oo axis ci co nest a cu
  have z : u ∘ i.toTestFace.map = 0 := funext zero
  simpa [z,cell] using h

end PlasmaLean.Circular.CoilControl.SmoothBoundary
