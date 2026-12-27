/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallDefectLocal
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


namespace WallVacuum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →ₗ[ℝ] (Space → Space)) {L : Set Space} (t : X)
    {B H : Space → Space} {D Ω P : Set Space}


/-- Physical squared defect of the moving minimizer against the given C¹
continuation, integrated on the actual displaced domain. Only values and
derivatives on the original shell enter the limiting coefficient. -/
theorem wall_defect (cl : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => F p.1 p.2))
    (fix : ∀ t x, x ∉ L → F t x = 0)
    (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (vac : VacuumField Ω H) (sub : closure D ⊆ Ω)
    (a : HarmonicSide P) (ext : D ⊆ P) (closed : closure (interior P) = P) :
    let B := H + a.Y
    ∃ (b : MemLp B 2 (volume.restrict D))
      (q : MemLp (frozen (F t) B) 2 (volume.restrict D))
      (W : ℝ → ShellL2 D →L[ℝ] ShellL2 D) (u : ℝ → ShellL2 D),
      W 0 = ContinuousLinearMap.id ℝ _ ∧ u 0 = b.toLp B ∧
      (∀ᶠ r in 𝓝 (0:ℝ), FluxWeight F (r • t) D (W r) ∧ WeightedLeast D B (W r) (u r)) ∧
      ∀ Φ : ℝ → Space ≃ₜ Space,
      (∀ᶠ r in 𝓝 (0:ℝ), (∀ x, Φ r x = move F (r • t) x) ∧ ContDiff ℝ 2 (Φ r)) →
      Tendsto (fun r => (∫ y in Φ r '' D, ‖pushField (Φ r) (u r) y - B y‖^2) / r^2)
        (𝓝[≠] 0) (𝓝 (‖project D (q.toLp _)‖^2)) := by
  intro B
  obtain ⟨b,q,W,u,e,h,w,d,_⟩ := wall_weight F t cl sm fix cp md vac sub a ext closed
  refine ⟨b,q,W,u,e,h,w,?_⟩
  intro Φ phi
  obtain ⟨cb,_,div⟩ := corrected_local vac sub a ext closed
  obtain ⟨p,z,dp,eq⟩ := local_pull F t cl fix sm cp md vac.isOpen sub cb div b q
  have du : HasDerivAt (u-p) (project D (q.toLp _)) 0 := by
    have r := d.sub dp
    rw [sub_neg_eq_add,add_comm,← sub_eq_add_neg] at r
    exact r
  have zero : (u-p) 0 = 0 := by rw [Pi.sub_apply,z,h,sub_self]
  have lim := weight_limit F t cl sm fix (w.mono fun _ hr => hr.1)
  apply (squared_limit lim zero du).congr'
  have path : Tendsto (fun r : ℝ => r • t) (𝓝 0) (𝓝 (0:X)) := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const t).continuousAt.tendsto
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [eq,w,phi,path.eventually (graph_orientation F cl sm fix)] with r hr wr ph reg
  rw [defect_integral F (r • t) md ph.1 ph.2 reg wr.1 hr (u r),Pi.sub_apply]

end WallVacuum

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
