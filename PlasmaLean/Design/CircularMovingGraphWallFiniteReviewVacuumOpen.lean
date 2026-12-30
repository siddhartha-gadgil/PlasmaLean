/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewVacuumIdentity
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewVacuumOuter
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeSheetFix

/-! # Vacuum minimization and lift independence on the open exterior -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ Φ χ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {P B V X Y Z : Space → Space} {f g : Label}

/-- The vacuum field restricts to the open gap, deleting the boundary torus. -/
theorem vacuum_open_side (u : WallData v H μ p q b i o U J D W Ψ C) :
    Side (W \ closure (core v.S v.w)) (H+v.correction.Y) := by
  have a := outer_side u
  have s : W \ closure (core v.S v.w) ⊆ W \ core v.S v.w :=
    fun _ h => ⟨h.1,fun k => h.2 (subset_closure k)⟩
  obtain ⟨Ω,op,h,c⟩ := a.ext
  exact ⟨a.cp.of_isClosed_subset isClosed_closure (closure_mono s),
    u.wall.op.measurableSet.diff isClosed_closure.measurableSet,
    ⟨Ω,op,(closure_mono s).trans h,c⟩,fun _ h => a.curl _ (s h),fun _ h => a.div _ (s h)⟩

/-- At rest, the corrected field is stationary for all zero-flux increments. -/
theorem vacuum_open_static (u : WallData v H μ p q b i o U J D W Ψ C) :
    Gap.Static (W \ closure (core v.S v.w)) (H+v.correction.Y) (Homeomorph.refl _)
      (H+v.correction.Y) := by
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  have inc : closure (W \ closure (core v.S v.w)) ⊆ Ω :=
    (closure_mono sdiff_subset).trans (u.wall.inside.trans (interior_subset.trans sub))
  have a := vacuum_open_side u
  have m := side_mem a
  have r := corrected_visible a.cp a.md vac inc v.correction (fun _ h x => h.2 (subset_closure x)) m
  constructor
  · rw [Allowed,Evolution.Rest.transport,Homeomorph.refl_apply,image_id]
    exact ⟨m,fun _ _ => rfl⟩
  simp only [Homeomorph.refl_apply,image_id]
  intro X h
  exact (integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)).trans
    (h.orthogonal a.cp m r)

/-- The exact physical least-norm representative at the identity. -/
theorem vacuum_open_identity (u : WallData v H μ p q b i o U J D W Ψ C) :
    let Ω := W \ closure (core v.S v.w)
    let B₂ := H+v.correction.Y
    Allowed Ω (Homeomorph.refl _) B₂ B₂ ∧
    ∀ X, Allowed Ω (Homeomorph.refl _) B₂ X →
      Load.energy Ω X = Load.energy Ω B₂ + Load.energy Ω (X-B₂) ∧
      (Load.energy Ω X = Load.energy Ω B₂ ↔ X =ᵐ[volume.restrict Ω] B₂) := by
  refine ⟨(vacuum_open_static u).flux,?_⟩
  intro X h
  simpa only [Homeomorph.refl_apply,image_id] using
    static_identity (vacuum_open_static u) (vacuum_open_side u) h

/-- The open vacuum domains and admissible fields agree for arbitrary charts
with compactly supported displacement in W coinciding on the outer sheet. -/
theorem vacuum_open_outer (u : WallData v H μ p q b i o U J D W Ψ C)
    (globalB : GlobalMagnetic (v.field H))
    (w : Chart W V Φ) (z : Chart W X χ)
    (sv : tsupport V ⊆ W) (sx : tsupport X ⊆ W)
    (eo : EqOn Φ χ (range (torusMap v.S v.w))) :
    FreeGap (W \ closure (core v.S v.w)) (H+v.correction.Y) Φ χ := by
  have ne : (core v.R v.z).Nonempty := ⟨_,u.pressure.2.1⟩
  have sub : core v.R v.z ⊆ core v.S v.w := subset_closure.trans v.nested
  have oc := image_core v.dom.outer v.dom.co (ne.mono sub) eo
  have ig : Φ '' (W \ closure (core v.S v.w)) = χ '' (W \ closure (core v.S v.w)) := by
    rw [image_sdiff Φ.injective,image_sdiff χ.injective,w.keep,z.keep,
      Φ.image_closure,χ.image_closure,oc]
  have c (Y : Space → Space) (cy : ContDiff ℝ 1 Y) : ContDiff ℝ 1 (discrepancy Φ χ Y) :=
    (pull_smooth w.smooth cy).sub (pull_smooth z.smooth cy)
  have b' (Y) (d : ContDiff ℝ 1 Y) :=
    null_core u.reg u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co
      u.last u.outer w.smooth z.smooth eo (c Y d)
  have gb (Y) (d : ContDiff ℝ 1 Y) :=
    (BoundaryNull.wall (c Y d) (supported_discrepancy w z sv sx Y)).diff ((b' Y d).on_closure v.dom.outer) (c Y d)
      u.wall.cp isClosed_closure.measurableSet u.gap
  refine free_gap w z (vacuum_open_side u) globalB ?_ ig gb
  intro x hx
  have n : x ∉ core v.R v.z := fun h => hx.2 (subset_closure (sub h))
  have no : x ∉ core v.S v.w := fun h => hx.2 (subset_closure h)
  simp [TraceVacuum.field,no,n]

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
