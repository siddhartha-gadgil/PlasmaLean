/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistMotion

/-! # Regularity of the winding parametrization of the section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {B : Plane → Space} {t x r b : ℝ} {g : Plane → ℝ} {V : Set Space} {W : Space → Space}

def sectionOf (R z : ℝ → ℝ → ℝ) (g : Plane → ℝ) (s : ℝ) :=
  slice R z (g (s,0),0)

theorem section_regular (h : IrrationalTorus p R z ι)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (a : WindingTrace (torusMap R z) B t x r b)
    (ag : AnalyticOnNhd ℝ g univ) (right : ∀ q : Plane, a.A (g q,q.2) = q.1) (s : ℝ) :
    AnalyticAt ℝ (sectionOf R z g) s ∧ deriv (sectionOf R z g) s ≠ 0 := by
  let q : ℝ → Plane := fun u => (g (u,0),0)
  have aq : AnalyticAt ℝ q s :=
    ((ag (s,0) trivial).comp (f := fun u => (u,0)) (analyticAt_id.prod analyticAt_const)).prod
      analyticAt_const
  have an : AnalyticAt ℝ (sectionOf R z g) s :=
    (slice_analytic ak (q s) trivial).comp (f := q) aq
  refine ⟨an,?_⟩
  intro zero
  have l : HasDerivAt (fun u => ((0:ℝ),sectionOf R z g u)) 0 s :=
    (hasDerivAt_const s 0).prodMk (zero ▸ an.differentiableAt.hasDerivAt)
  have d := (point_smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s l
  have e : point ∘ (fun u => ((0:ℝ),sectionOf R z g u)) = torusMap R z ∘ q :=
    funext fun u => point_slice _ _ (q u)
  rw [e,map_zero] at d
  have k := (ak (q s) trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt s aq.differentiableAt.hasDerivAt
  have nz : deriv q s = 0 :=
    h.2.2.2.2.1.immersion _ ((k.unique d).trans (map_zero _).symm)
  have da := (a.aa (q s) trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt s aq.differentiableAt.hasDerivAt
  rw [nz,map_zero,show a.A ∘ q = id from funext fun u => right (u,0)] at da
  exact zero_ne_one (da.unique (hasDerivAt_id s))

end Persist

end PlasmaLean.Circular.Construction.Flow
