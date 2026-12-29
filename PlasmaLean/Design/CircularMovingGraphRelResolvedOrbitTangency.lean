/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitDefining
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitInitial

/-! # Nonvanishing and tangency on the magnetic torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open Forms Contract Design.RationalStellarator PolynomialField Vacuum
open Fields.QSRank
open scoped Classical

namespace Resolved.Orbit
open InnerProductSpace

variable {K : Plane → Space} {R Z : ℝ → ℝ → ℝ} {U : Set Space}
  {ι : ℝ} {B : Space → Space}

theorem magnetic_nonzero (e : EmbeddedTorus R Z) (f : FieldTorus B R Z ι) :
    ∀ z ∈ range (Forms.torusMap R Z), B z ≠ 0 := by
  rintro _ ⟨⟨θ,φ⟩,rfl⟩ j
  let p := fun t : ℝ => (θ + t*ι,φ+t)
  have p0 : p 0 = (θ,φ) := by simp [p]
  have dp : HasDerivAt p (ι,1) 0 := by
    simpa [p] using (((hasDerivAt_id' (0:ℝ)).mul_const ι).const_add θ).prodMk
      ((hasDerivAt_id' (0:ℝ)).const_add φ)
  obtain ⟨c,hc⟩ := f.flow θ φ
  change HasDerivAt (Forms.torusMap R Z ∘ p) (c • B (Forms.torusMap R Z (θ,φ))) 0 at hc
  have d := ((e.toPeriodicC2Torus.contDiff_torusMap.differentiable
    (by norm_num)) (p 0)).hasFDerivAt.comp_hasDerivAt 0 dp
  have v := d.unique hc
  rw [p0,j,smul_zero,← map_zero (fderiv ℝ (Forms.torusMap R Z) (θ,φ))] at v
  have a := congrArg Prod.snd (e.immersion _ v)
  simp at a

theorem magnetic_normal {h : Space → ℝ} (e : EmbeddedTorus R Z) (f : FieldTorus B R Z ι)
    (c : ContDiff ℝ 2 h) (a : ∀ q, h (Forms.torusMap R Z q) = 0) :
    ∀ z ∈ range (Forms.torusMap R Z), ⟪B z,gradient h z⟫ = 0 := by
  rintro _ ⟨q,rfl⟩
  obtain ⟨v,u⟩ := field_line_tangent f e q
  have b := (c.differentiable (by norm_num) (Forms.torusMap R Z q)).hasGradientAt.hasFDerivAt.comp q
    ((e.contDiff_torusMap.differentiable (by norm_num)) q).hasFDerivAt
  have w : h ∘ Forms.torusMap R Z = fun _ => 0 := funext a
  rw [w] at b
  have t := DFunLike.congr_fun (b.unique (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) q)) v
  rw [ContinuousLinearMap.comp_apply,u] at t
  rw [real_inner_comm]
  exact t

end Resolved.Orbit

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
