/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatShape

/-! # The limiting graph estimate for possibly singular parametrizations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Forms Contract
namespace CrossingSize
namespace Shape
open MeasureTheory.Measure

variable {s : Set Plane} {f : Plane → Space}

/-- Projection of the full rank graph is nonexpanding, even at a fold of the original chart. -/
theorem regular_bound (hs : IsCompact s) (c : ContDiff ℝ 2 f) {r : ℝ} (h : 0 < r) :
    μHE[2] (f '' s) ≤ ENNReal.ofReal (∫ q in s, factor r (fderiv ℝ f q)) := by
  have g : LipschitzOnWith 1 WithLp.fst (graph r f '' s) := by
    intro a _ b _
    simpa using WithLp.edist_fst_le a b
  have a := euclideanHausdorffMeasure_image_le_lintegral_normDet (h:=f)
    (g':=fun q => tangent r (fderiv ℝ f q)) hs.measurableSet g
    (fun _ _ => rfl) (fun q _ => deriv (c.differentiable (by norm_num) q) r)
    (fun _ _ => tangent_injective h _) (graph_injective h f).injOn
  have cd : Continuous (fun q => factor r (fderiv ℝ f q)) :=
    continuous_factor.comp (continuous_const.prodMk (c.continuous_fderiv (by norm_num)))
  rw [ofReal_integral_eq_lintegral_ofReal (cd.continuousOn.integrableOn_compact hs)
    (Filter.Eventually.of_forall fun _ => factor_nonneg _ _)]
  simpa only [factor,Plane,finrank_euclideanSpace, Fintype.card_fin] using a

/-- Sending the auxiliary graph height to zero retains precisely the projected area. -/
theorem chart_bound (hs : IsCompact s) (c : ContDiff ℝ 2 f) :
    μHE[2] (f '' s) ≤ ENNReal.ofReal (∫ q in s, factor 0 (fderiv ℝ f q)) := by
  have t : Continuous (fun r : ℝ => ∫ q in s, factor r (fderiv ℝ f q)) := by
    apply continuous_parametric_integral_of_continuous _ hs
    exact continuous_factor.comp (continuous_fst.prodMk
      ((c.continuous_fderiv (by norm_num)).comp continuous_snd))
  exact ge_of_tendsto (ENNReal.tendsto_ofReal ((t.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0)))) (eventually_nhdsWithin_of_forall fun _ h =>
      regular_bound hs c h)

def unwrap : Plane →L[ℝ] Gross.Angle :=
  (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

theorem preserving : MeasurePreserving unwrap volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem unit_left : unwrap ((EuclideanSpace.basisFun (Fin 2) ℝ) 0) = (1,0) := by
  ext <;> simp [unwrap,EuclideanSpace.basisFun_apply]

theorem unit_right : unwrap ((EuclideanSpace.basisFun (Fin 2) ℝ) 1) = (0,1) := by
  ext <;> simp [unwrap,EuclideanSpace.basisFun_apply]

theorem flat (A : Gross.Angle →L[ℝ] Space) :
    factor 0 (A.comp unwrap) = ‖cross (A (1,0)) (A (0,1))‖ := by
  apply (sq_eq_sq₀ (factor_nonneg _ _) (norm_nonneg _)).mp
  have k (u v : Space) : ⟪cross u v,cross u v⟫ = ⟪u,u⟫ * ⟪v,v⟫ - ⟪u,v⟫ ^ 2 := by
    simp only [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    simp
    ring
  rw [square,← real_inner_self_eq_norm_sq,k]
  have e (j : Fin 2) : columns 0 (A.comp unwrap) j = WithLp.toLp 2
      (A (unwrap ((EuclideanSpace.basisFun (Fin 2) ℝ) j)),(0 : Plane)) := by
    change WithLp.toLp 2 (A (unwrap ((EuclideanSpace.basisFun (Fin 2) ℝ) j)),
      (0:ℝ) • ((EuclideanSpace.basisFun (Fin 2) ℝ) j)) = _
    rw [zero_smul]
  simp only [e,unit_left,unit_right,WithLp.prod_inner_apply]
  simp

def wrap (q : Gross.Angle) : Plane := WithLp.toLp 2 ![q.1,q.2]

theorem unwrap_wrap (q : Gross.Angle) : unwrap (wrap q) = q := rfl

theorem wrap_unwrap (z : Plane) : wrap (unwrap z) = z := by
  ext i
  fin_cases i <;> rfl

theorem wrap_cont : Continuous wrap := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  exact continuous_snd

end Shape
end CrossingSize

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
