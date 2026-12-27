/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallDefectLoss
public import PlasmaLean.Design.CircularMovingGraphWallFamily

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


namespace WallVacuum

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
theorem motion_loss (data : WallData v H μ p q b i o U V E R Ψ C)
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
      Tendsto (fun r => ⟪W r (u r-b.toLp B),u r-b.toLp B⟫ / r^2) (𝓝[≠] 0)
        (𝓝 (‖(invisibleSpace D).starProjection (q.toLp _)‖^2)) ∧
      ‖q.toLp _‖^2 - ‖(invisibleSpace D).starProjection (q.toLp _)‖^2 = ‖project D (q.toLp _)‖^2 ∧
      WallResponse v H R g (project D (q.toLp _)) := by
  intro D B
  obtain ⟨Ω,vac,sub,ej⟩ := data.pressure.2.2.1
  have cp : IsCompact (closure D) :=
    data.wall.cp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have md : MeasurableSet D := data.wall.op.measurableSet.diff v.dom.oo.measurableSet
  have inc : closure D ⊆ Ω :=
    (closure_mono (show D ⊆ R from sdiff_subset)).trans
      (data.wall.inside.trans (interior_subset.trans sub))
  have closed : closure (interior (core v.S v.w)ᶜ) = (core v.S v.w)ᶜ := by
    rw [← data.outer,← image_compl_eq Ψ.bijective,← Ψ.image_interior,← Ψ.image_closure,
      exterior_closed o data.ref.oo]
  obtain ⟨b,q,W,u,e,h,w,loss,split⟩ :=
    wall_loss F t cl sm fix cp md vac inc v.correction (fun _ hx => hx.2) closed
  have sol : Solves D (fun a => -facePair (torusMap v.S v.w) B g a) (frozen (F t) B) :=
    ⟨q,fun _ ca => vacuum_work v data.ref data.axis data.reg data.last data.outer
      data.wall.op data.wall.cp data.wall.inside data.gap vac sub ej motion ca⟩
  exact ⟨b,q,W,u,e,h,w,loss,split,(sol.minimum cp).1⟩
end WallVacuum

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
