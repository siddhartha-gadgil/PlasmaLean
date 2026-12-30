/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitHeatTen

/-! # First-order approximation of a tangency by motion on a surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Grazing
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

variable {f g : ℝ → Space} {v : Space}

/-- Every differentiable curve touching the frontier from inside has
the first-order data of a curve in the frontier. -/
def Along (A : Set Space) :=
  ∀ {t : ℝ} {f : ℝ → Space} {v : Space}, HasDerivAt f v t → f t ∈ frontier A →
    (∀ᶠ s in 𝓝 t, f s ∈ closure A) →
    ∃ g : ℝ → Space, g t = f t ∧ HasDerivAt g v t ∧
      ∀ᶠ s in 𝓝 t, g s ∈ frontier A

abbrev PlaneCoord := (ℝ × ℝ) × ℝ

theorem along_chart (p : HasDerivAt f v t) (h : ∀ᶠ s in 𝓝 t, f s ∈ closure A)
    (e : OpenPartialHomeomorph Space PlaneCoord)
    (a : f t ∈ e.source) (b : (e (f t)).2 = 0)
    (j : ∀ x ∈ e.source, x ∈ frontier A ↔ (e x).2 = 0)
    (s : (∀ᶠ x in 𝓝 (f t), x ∈ A ↔ 0 < (e x).2) ∨
      (∀ᶠ x in 𝓝 (f t), x ∈ A ↔ (e x).2 < 0))
    (d : DifferentiableAt ℝ e (f t)) (r : DifferentiableAt ℝ e.symm (e (f t))) :
    ∃ g : ℝ → Space, g t = f t ∧ HasDerivAt g v t ∧
      ∀ᶠ s in 𝓝 t, g s ∈ frontier A := by
  let w := fderiv ℝ e (f t) v
  let F := e ∘ f
  have u : HasDerivAt F w t := d.hasFDerivAt.comp_hasDerivAt t p
  have m : HasDerivAt (fun s => (F s).2) w.2 t :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t u
  have l : ∀ᶠ s in 𝓝 t, f s ∉ A → (F s).2 = 0 := by
    filter_upwards [h,p.continuousAt.eventually (e.open_source.eventually_mem a)] with s hs y
    exact fun z => (j _ y).mp ⟨hs,fun q => z (interior_subset q)⟩
  have z : w.2 = 0 := by
    rcases s with s|s
    · refine IsLocalMin.hasDerivAt_eq_zero ?_ m
      filter_upwards [l,p.continuousAt.eventually s] with y i k
      change (e (f t)).2 ≤ (F y).2
      rw [b]
      exact if h : f y ∈ A then (k.mp h).le else (i h).symm.le
    refine IsLocalMax.hasDerivAt_eq_zero ?_ m
    filter_upwards [l,p.continuousAt.eventually s] with y i k
    change (F y).2 ≤ (e (f t)).2
    rw [b]
    exact if h : f y ∈ A then (k.mp h).le else (i h).le
  let G := fun s => ((F s).1, (0:ℝ))
  have l : HasDerivAt (fun s => (F s).1) w.1 t :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t u
  have m : HasDerivAt G w t := by
    have n := l.prodMk (hasDerivAt_const t (0:ℝ))
    rwa [show (w.1,(0:ℝ)) = w from Prod.ext rfl z.symm] at n
  have c : G t = e (f t) := Prod.ext rfl b.symm
  have a' : HasDerivAt f (fderiv ℝ e.symm (e (f t)) w) t := by
    apply (r.hasFDerivAt.comp_hasDerivAt t u).congr_of_eventuallyEq
    filter_upwards [p.continuousAt.eventually (e.open_source.eventually_mem a)] with x i
    exact (e.left_inv i).symm
  have r' : HasFDerivAt e.symm (fderiv ℝ e.symm (e (f t))) (G t) := c.symm ▸ r.hasFDerivAt
  refine ⟨e.symm ∘ G,by rw [Function.comp_apply,c,e.left_inv a],
    ?_,?_⟩
  · exact (a'.unique p) ▸ (r'.comp_hasDerivAt t m)
  have k : G t ∈ e.target := by rw [c]; exact e.map_source a
  filter_upwards [m.continuousAt.eventually (e.open_target.eventually_mem k)] with x i
  apply (j _ (e.map_target i)).mpr
  rw [e.right_inv i]

end Grazing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
