/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWindingTrace
public import PlasmaLean.Design.CircularCollarConstruction

/-! # Vacuum collars for traces with arbitrary poloidal period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open scoped RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow

open Forms Vacuum

namespace WindingTrace

variable {K B : Map3} {t x r b : ℝ}

theorem extension (a : WindingTrace K B t x r b) (ak : AnalyticOnNhd ℝ K univ)
    (imm : ∀ y, Function.Injective (fderiv ℝ K y)) : ∀ y, Cauchy.Extends K a.X y :=
  fun y => Cauchy.immersed_extension (ak y trivial) (a.ax y trivial) (a.af y trivial)
    (Eventually.of_forall a.dual) (imm y)

def HasCollar (a : WindingTrace K B t x r b) :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ V : Space → Space,
    VacuumField (Metric.thickening δ (range K)) V ∧
    AnalyticOnNhd ℝ V (Metric.thickening δ (range K)) ∧ (∀ y, V (K y) = a.X y) ∧
    ∀ W : Space → Space, VacuumField (Metric.thickening δ (range K)) W →
      (∀ y, W (K y) = a.X y) → EqOn V W (Metric.thickening δ (range K))

theorem collar {R z : ℝ → ℝ → ℝ} (a : WindingTrace (torusMap R z) B t x r b)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ) (emb : EmbeddedTorus R z) :
    a.HasCollar := by
  obtain ⟨δ,pd,V,v,val⟩ := Cauchy.torus_collar emb emb.injective a.xa a.xu
    (a.extension ak emb.immersion)
  exact ⟨δ,pd,V,v,vacuum_analytic v,val,fun W w e =>
    Cauchy.collar_unique (emb.contDiff_torusMap.differentiable (by norm_num))
      emb.immersion v w (fun y => (val y).trans (e y).symm) (Subset.refl _)⟩

end WindingTrace

end PlasmaLean.Circular.CoilControl.Newton
