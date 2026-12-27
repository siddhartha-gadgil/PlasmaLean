/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedFrame

/-! # Tangent frames for displaced pressure interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency

theorem evaluated_two (A : VectorModes) : ContDiff ℝ 2 (evaluated A) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
    (f := fun (x : Plane) j => synthesis 18 (A j) x)
  exact contDiff_pi.mpr fun j => synthesis_smooth (s := 18) (m := 2) (by norm_num) _

theorem chart_three (i : CurvedFace) (pos : ∀ a b, 0 < i.R a b) (x : ScalarModes) :
    ContDiff ℝ 3 (i.chart (synthesis 19 x)) :=
  i.ak.contDiff.add ((synthesis_smooth (s := 19) (m := 3) (by norm_num) x).smul
    (i.meridional_smooth pos))

def FluxFrame (K X Y : Map3) : Prop :=
  ∃ U V : Plane → Plane, MovedFrame U V ∧
    (∀ q, fderiv ℝ K q (U q) = faceJac K q • X q) ∧
    (∀ q, fderiv ℝ K q (V q) = faceJac K q • Y q)

theorem evaluated_frame {R z : ℝ → ℝ → ℝ} {X Y : Space → Space}
    {A B : VectorModes} {l c : ℝ} (pl : 0 < l) (pc : 0 < c)
    (g : TraceGap (evaluated A) (evaluated B) c)
    (tor : EmbeddedTorus R z) (ck : ContDiff ℝ 3 (torusMap R z))
    (ex : ∀ q, X (torusMap R z q) = l • evaluated A q)
    (ey : ∀ q, Y (torusMap R z q) = l • evaluated B q)
    (tx : ∀ q, ∃ v, fderiv ℝ (torusMap R z) q v = l • evaluated A q)
    (ty : ∀ q, ∃ v, fderiv ℝ (torusMap R z) q v = l • evaluated B q) :
    FluxFrame (torusMap R z) (X ∘ torusMap R z) (Y ∘ torusMap R z) := by
  have a : X ∘ torusMap R z = fun q => l • evaluated A q := funext ex
  have b : Y ∘ torusMap R z = fun q => l • evaluated B q := funext ey
  refine (g.scale (A' := X ∘ torusMap R z) (B' := Y ∘ torusMap R z) pl ex ey).moved_frame
    (mul_pos pl pc) ck tor.immersion ?_ ?_ ?_ ?_ ?_
  · rw [a]
    exact (contDiff_const (c := l)).smul (evaluated_two A)
  · rw [b]
    exact (contDiff_const (c := l)).smul (evaluated_two B)
  · rw [a]; exact tx
  · rw [b]; exact ty
  intro t ht q
  have k : torusMap R z (q+t) = torusMap R z q := by
    rcases ht with rfl|rfl
    · exact tor.periodicTorus.torusMap_add_θ q
    · exact tor.periodicTorus.torusMap_add_φ q
  exact ⟨k,congrArg X k,congrArg Y k⟩

/-- Both area-weighted tangential frames for a realized magnetic field. -/
theorem moved_frames (i o : CurvedFace) (pi : ∀ a b, 0 < i.R a b) (po : ∀ a b, 0 < o.R a b)
    {K Ω : Set Space} {n : ℕ} {j : Jet K n} {A B D E : VectorModes} {l c : ℝ}
    (v : TraceVacuum l j (evaluated A) (evaluated B) (evaluated D) (evaluated E))
    {x y : ScalarModes} (fi : torusMap v.R v.z = i.chart (synthesis 19 x))
    (fo : torusMap v.S v.w = o.chart (synthesis 19 y))
    (pl : 0 < l) (pc : 0 < c)
    (gi : TraceGap (evaluated A) (evaluated B) c) (go : TraceGap (evaluated D) (evaluated E) c)
    {H : Space → Space} (vac : VacuumField Ω H) (sub : K ⊆ Ω) (ej : j = jet K n H) :
    FluxFrame (torusMap v.R v.z) (v.F ∘ torusMap v.R v.z) (v.G ∘ torusMap v.R v.z) ∧
    FluxFrame (torusMap v.S v.w) (v.G ∘ torusMap v.S v.w)
      ((H+v.correction.Y) ∘ torusMap v.S v.w) := by
  refine ⟨evaluated_frame pl pc gi v.dom.inner (fi.symm ▸ chart_three i pi x)
    v.trace₁ v.trace₂ v.tangent₁ v.tangent₂,
    evaluated_frame pl pc go v.dom.outer (fo.symm ▸ chart_three o po y)
    v.trace₃ ?_ v.tangent₃ v.tangent₄⟩
  intro q
  have e := v.trace₄ q
  have ev (p : ↥K) : jetValue j p = H p := by rw [ej,jetValue_vacuum vac sub]
  rw [ev] at e
  exact e

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
