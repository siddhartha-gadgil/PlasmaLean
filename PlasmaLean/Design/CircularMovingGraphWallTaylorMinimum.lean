/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallTaylor
public import PlasmaLean.Design.CircularMovingGraphWallDefectMotion

/-! # Second-order vacuum defect on the displaced shell -/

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


namespace WallPath
open WallVacuum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →ₗ[ℝ] (Space → Space)) {L : Set Space} (t : X)
    {B H : Space → Space} {D Ω P : Set Space}

open Fields.QSRank

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V E K R : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G Y : Map3} {f g : Label} {I J : Space → Space}
    {v : TraceVacuum l j A M G Y}

/-- Specialization of the nonlinear vacuum decrement to the same wall
response used by the ideal energy bound. -/
theorem motion_limit (data : WallData v H μ p q b i o U V E R Ψ C)
    (motion : WallMotion i o Ψ R f g I J (F t))
    (cl : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => F p.1 p.2))
    (fix : ∀ t x, x ∉ L → F t x = 0) :
    let D := R \ core v.S v.w
    let B := H + v.correction.Y
    ∃ (b : MemLp B 2 (volume.restrict D))
      (q : MemLp (frozen (F t) B) 2 (volume.restrict D))
      (W : ℝ → ShellL2 D →L[ℝ] ShellL2 D) (u : ℝ → ShellL2 D),
      W 0 = ContinuousLinearMap.id ℝ _ ∧ u 0 = b.toLp B ∧
      (∀ᶠ r in 𝓝 (0:ℝ), FluxWeight F (r • t) D (W r) ∧ WeightedLeast D B (W r) (u r) ∧
        ⟪W r (u r),u r⟫ = ⟪W r (b.toLp B),b.toLp B⟫ -
          ⟪W r (u r-b.toLp B),u r-b.toLp B⟫) ∧
      WallResponse v H R g (project D (q.toLp _)) ∧
      Tendsto (fun r => (⟪W r (u r),u r⟫ - Load.energy D B -
        2*r*(∫ x in D, first (F t) B 0 x))/r^2) (𝓝[≠] 0)
        (𝓝 ((∫ x in D, second (F t) B 0 x) - Load.energy D (frozen (F t) B) +
          ‖project D (q.toLp _)‖^2)) := by
  intro D B
  obtain ⟨Ω,vac,sub,ej⟩ := data.pressure.2.2.1
  have cp : IsCompact (closure D) :=
    data.wall.cp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have md : MeasurableSet D := data.wall.op.measurableSet.diff v.dom.oo.measurableSet
  have inc : closure D ⊆ Ω :=
    (closure_mono (show D ⊆ R from sdiff_subset)).trans
      (data.wall.inside.trans (interior_subset.trans sub))
  have cb : ContinuousOn B (closure D) :=
    (vac.contDiffOn.continuousOn.mono inc).add v.correction.cy.continuous.continuousOn
  have cv : ContDiff ℝ 2 (F t) := sm.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨b,q,W,u,e,h,w,loss,split,resp⟩ := motion_loss F t data motion cl sm fix
  refine ⟨b,q,W,u,e,h,w,resp,?_⟩
  have h0 : (∫ x in D, material (F t) B 0 2 0 x) = Load.energy D B := by
    simp only [material_zero,Load.energy,mul_zero,zero_div,add_zero]
  have h' := material_limit cv cp md cb 0 (show (1:ℝ) < 2 by norm_num)
  rw [h0,mul_zero,zero_mul,add_zero] at h'
  have qe : Load.energy D (frozen (F t) B) = ‖q.toLp _‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [q.coeFn_toLp] with x hx
    rw [hx,real_inner_self_eq_norm_sq]
  rw [qe,← split,← add_sub_assoc,sub_add_cancel]
  apply (h'.sub loss).congr'
  filter_upwards [w.filter_mono nhdsWithin_le_nhds] with r hr
  rw [hr.2.2,flux_material F t cv r 2 hr.1 b]
  ring

end WallPath

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
