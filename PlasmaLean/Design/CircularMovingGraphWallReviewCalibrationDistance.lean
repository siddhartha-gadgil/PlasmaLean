/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationOutward

/-! # Signed distance and scalar extensions in a corrected collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

def coord (b : Audit.Custom.Normal Ψ i) (x : Space) : BoxPoint :=
  if h : x ∈ b.band then ((form h).choose,(form h).choose_spec.2.choose) else 0

def distOut (b : Audit.Custom.Normal Ψ i) (x : Space) := (coord b x).1

def along (b : Audit.Custom.Normal Ψ i) (g : Label) (x : Space) := g (coord b x).2

theorem coord_line (hx : x ∈ b.band) :
    |(coord b x).1| ≤ b.width ∧ line Ψ i (coord b x) = x := by
  rw [coord,dite_eq_left hx]
  exact ⟨(form hx).choose_spec.1,(form hx).choose_spec.2.choose_spec⟩

theorem coord_unique (b : Audit.Custom.Normal Ψ i) (h : |r| ≤ b.width) (p : Plane) :
    distOut b (line Ψ i (r,p)) = r ∧ i.map (coord b (line Ψ i (r,p))).2 = i.map p := by
  obtain ⟨f,a⟩ := coord_line (line_mem b h p)
  exact unique b f h a

theorem along_line (b : Audit.Custom.Normal Ψ i) (h : |r| ≤ b.width) (p : Plane)
    (g₀ : i.Descends g) : along b g (line Ψ i (r,p)) = g p :=
  g₀ _ _ (coord_unique b h p).2

theorem dist_zero (b : Audit.Custom.Normal Ψ i) (p : Plane) :
    distOut b (movedPoint Ψ i p) = 0 := by
  simpa only [zero] using (coord_unique b ((abs_zero (α:=ℝ)).le.trans b.pos.le) p).1

theorem coordinate (x : Space) (hx : x ∈ strip b) :
    ContDiffAt ℝ 2 (distOut b) x := by
  obtain ⟨T,t,e⟩ := inverse hx
  refine t.fst.congr_of_eventuallyEq ?_
  filter_upwards [e] with y h
  exact (congrArg (distOut b) h.2.symm).trans (coord_unique b h.1.le (T y).2).1

theorem lift_cont (x : Space) (hx : x ∈ strip b) (c : Continuous g) (t : i.Descends g) :
    ContinuousAt (along b g) x := by
  obtain ⟨T,a,e⟩ := inverse hx
  refine (c.continuousAt.comp a.continuousAt.snd).congr ?_
  filter_upwards [e] with y h
  exact ((congrArg (along b g) h.2.symm).trans (along_line b h.1.le (T y).2 t)).symm

theorem dist_deriv (b : Audit.Custom.Normal Ψ i) (h : RegularMove Ψ)
    (p : Plane) (v : Space) :
    fderiv ℝ (distOut b) (movedPoint Ψ i p) v = ⟪v,outward Ψ i p⟫ := by
  let d : BoxPoint := (0,p)
  have e : distOut b ∘ Audit.tube Ψ i =ᶠ[𝓝 d] fun z : BoxPoint => -z.1 := by
    filter_upwards [(continuous_fst.abs.continuousAt (x := d)).eventually
      (gt_mem_nhds (show |d.1| < b.width by simpa [d] using b.pos))] with y hy
    have a := (coord_unique b ((abs_neg y.1).trans_lt hy).le y.2).1
    rw [line_tube,neg_neg] at a
    exact a
  have k : Audit.tube Ψ i d = movedPoint Ψ i p := Audit.tube_zero _ _ _
  have a := ((coordinate _ (strip_mem b p)).differentiableAt (by norm_num))
  have n : HasFDerivAt (fun z : BoxPoint => -z.1) (-(ContinuousLinearMap.fst ℝ ℝ Plane)) d :=
    (hasFDerivAt_fst (𝕜 := ℝ)).neg
  have m := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp d (k.symm ▸ a) ((tube_smooth h i).differentiable (by norm_num) d),k,n.fderiv] at m
  have sur : Function.Surjective (fderiv ℝ (Audit.tube Ψ i) d) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (Audit.tube Ψ i) d).toLinearMap)
      cartEquiv.toLinearEquiv.finrank_eq).mp (tube_immersion h i p)
  obtain ⟨w,rfl⟩ := sur v
  rw [← ContinuousLinearMap.comp_apply,m]
  change -w.1 = _
  simp only [d,
    tube_deriv h,outward,inner_neg_right,inner_add_left,moved_perp h,real_inner_smul_left,
    real_inner_self_eq_norm_sq,h.normal_unit,one_pow,mul_one,zero_add]

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
