/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphScale

/-! # Scaling the shell field independently of the incident jet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace

variable {K : Set Space} {n : ℕ} {j : Jet K n} {l : ℝ}
  {a b d e : Map3}

/-- Scale only the middle vacuum field and both its traces. -/
def scale_shell (v : TraceVacuum l j a b d e) (t : ℝ) :
    TraceVacuum l j a (t • b) (t • d) e := by
  have cg := scale_side v.shellVac (fun _ m =>
    v.dom.middle ⟨subset_closure m.1,mt (@subset_closure _ _ _ _) m.2⟩) t
  refine ⟨v.R,v.z,v.S,v.w,v.U,v.V,v.F,t • v.G,v.correction,v.finite,v.dom,v.nested,
    v.inside,v.coreVac,cg,v.trace₁,?_,?_,v.trace₄,v.tangent₁,?_,?_,v.tangent₄⟩
  · intro q
    rw [Pi.smul_apply,v.trace₂,Pi.smul_apply,smul_comm t l]
  · intro q
    rw [Pi.smul_apply,v.trace₃,Pi.smul_apply,smul_comm t l]
  · intro q
    obtain ⟨z,h⟩ := v.tangent₂ q
    exact ⟨t • z,by rw [map_smul,h,Pi.smul_apply,smul_comm t l]⟩
  · intro q
    obtain ⟨z,h⟩ := v.tangent₃ q
    exact ⟨t • z,by rw [map_smul,h,Pi.smul_apply,smul_comm t l]⟩

/-- Independent shell scaling preserves both graphs and the exterior datum. -/
theorem scale_shell_graphs {i o : CurvedFace} {f g : Label}
    (v : i.OnGraphs o l j f g a b d e) (t : ℝ) :
    i.OnGraphs o l j f g a (t • b) (t • d) e := by
  obtain ⟨u,p,q⟩ := v
  exact ⟨scale_shell u t,p,q⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
