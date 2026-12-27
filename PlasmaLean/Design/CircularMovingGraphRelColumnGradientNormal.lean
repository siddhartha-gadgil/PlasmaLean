/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGradientMeas

/-! # Gradient estimates for product smoothing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Variation
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Multiplier

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

variable {L M h a ε : ℝ} {F : Y → ℝ} {v : ℝ → ℝ}

def normal (a : ℝ) (G : Y → ℝ) (x : Y) (u : ℝ) := bump a u * G (x-(u,0))

theorem normal_mass (p : 0 < a) {G : Y → ℝ} (i : Integrable G) :
    Integrable (Function.uncurry (normal a G)) ((volume : Measure Y).prod volume) ∧
    (∫ x, ∫ u, normal a G x u) = ∫ x, G x := by
  have b : Integrable (bump a : ℝ → ℝ) := (bump_smooth a (X:=ℝ)).continuous.integrable_of_hasCompactSupport (bump_compact p)
  let e : Y × ℝ ≃ᵐ Y × ℝ :=
    { toFun := fun z => (z.1-(z.2,0),z.2)
      invFun := fun z => (z.1+(z.2,0),z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      measurable_toFun := by change Measurable (fun z : Y × ℝ => (z.1-(z.2,(0:Space)),z.2)); fun_prop
      measurable_invFun := by change Measurable (fun z : Y × ℝ => (z.1+(z.2,(0:Space)),z.2)); fun_prop }
  have j : MeasurePreserving e ((volume : Measure Y).prod volume)
      ((volume : Measure Y).prod volume) := by
    refine ⟨e.measurable,?_⟩
    ext S m
    rw [Measure.map_apply e.measurable m,Measure.prod_apply_symm (e.measurable m),
      Measure.prod_apply_symm m]
    apply lintegral_congr
    intro t
    exact (measurePreserving_sub_right (volume : Measure Y) (t,0)).measure_preimage
      (show MeasurableSet ((fun x => (x,t)) ⁻¹' S) by exact (measurable_id.prodMk measurable_const) m).nullMeasurableSet
  have g : Function.uncurry (normal a G) = (fun z : Y × ℝ => G z.1 * bump a z.2) ∘ e :=
    funext fun z => mul_comm _ _
  have k : Integrable (Function.uncurry (normal a G)) ((volume : Measure Y).prod volume) :=
    g.symm ▸ j.integrable_comp_of_integrable (i.mul_prod b)
  refine ⟨k,?_⟩
  erw [← integral_prod (Function.uncurry (normal a G)) k,g,j.integral_comp e.measurableEmbedding (fun z : Y × ℝ => G z.1 * bump a z.2),
    integral_prod_mul,bump_integral p,mul_one]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Variation
