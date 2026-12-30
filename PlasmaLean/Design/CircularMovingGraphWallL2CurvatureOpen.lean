/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2FrameOpen

/-! # Strict reference bounds for the normal pressure derivatives persist -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space}
    {A B : Map3} {δ ε l m : ℝ} {Ψ : Space ≃ₜ Space} {W : Set Space}

private abbrev ErrorData := Shift × (Plane →L[ℝ] Space)

/-- Openness depends only on the first derivative of the chart and the
first jet of the surface trace. All directions are tested at once. -/
theorem curvature_open (a : ContDiff ℝ 1 A) (h : TraceCurvature i i.toTestFace.map A m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (Ψ : Space ≃ₜ Space) (W : Set Space) (B : Map3),
      Move Ψ W ε → ContDiff ℝ 1 B → Small ε (B - A) → TraceCurvature i (movedPoint Ψ i) B m := by
  let D (q : Plane) (r : ErrorData) :=
    (ContinuousLinearMap.id ℝ Space + r.1.1).comp (fderiv ℝ i.toTestFace.map q)
  let L := (Plane × Plane) × ErrorData
  let P (z : Plane × Plane) (r : ErrorData) :=
    areaJet (D z.1 r) * (‖r.2 + fderiv ℝ A z.1‖ * ‖r.1.2 + A z.1‖) <
      m * i.area z.1 * ‖D z.1 r z.2‖
  have d : Continuous (fun z : L => D z.1.1 z.2) :=
    (continuous_const.add continuous_snd.fst.fst).clm_comp
      ((show Continuous (fderiv ℝ i.toTestFace.map) from i.ak.fderiv.continuous).comp
        continuous_fst.fst)
  let S := angularCell ×ˢ sphere (0:Plane) 1
  have cp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _)
  have op : IsOpen {z : L | P z.1 z.2} :=
    isOpen_lt ((areaJet_continuous.comp d).mul
      ((continuous_snd.snd.add ((a.continuous_fderiv one_ne_zero).comp
        continuous_fst.fst)).norm.mul
        (continuous_snd.fst.snd.add (a.continuous.comp continuous_fst.fst)).norm))
      ((continuous_const.mul ((jac_cont i.toClockFace).comp continuous_fst.fst)).mul
        (d.clm_apply continuous_fst.snd).norm)
  have near (z : Plane × Plane) (hz : z ∈ S) : ∀ᶠ y : L in 𝓝 (z,0), P y.1 y.2 := by
    apply op.mem_nhds
    change P z 0
    simp only [P,D,Prod.fst_zero,Prod.snd_zero,add_zero,zero_add,ContinuousLinearMap.id_comp]
    exact h z.1 hz.1 z.2 (mem_sphere_zero_iff_norm.mp hz.2)
  filter_upwards [compact_near cp (p := P) near] with ε close Ψ W B b c sm q hq u hu
  have x := sm q hq
  have ans := close (q,u) ⟨hq,mem_sphere_zero_iff_norm.mpr hu⟩
    ((strain i Ψ q,(B-A) q),fderiv ℝ (B-A) q) (by
      rw [Prod.norm_def,Prod.norm_def]
      exact max_lt (max_lt (b.close _) x.1) x.2)
  have sub := (((c.differentiable one_ne_zero q).hasFDerivAt).sub
    (a.differentiable one_ne_zero q).hasFDerivAt).fderiv
  simp only [P,D,strain,Pi.sub_apply,sub,sub_add_cancel,add_sub_cancel] at ans
  rw [show faceJac (movedPoint Ψ i) q = areaJet (fderiv ℝ (movedPoint Ψ i) q) from rfl,
    moved_d i b.smooth]
  exact ans

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
