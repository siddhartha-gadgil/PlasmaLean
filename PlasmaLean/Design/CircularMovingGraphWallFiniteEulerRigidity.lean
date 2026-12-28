/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEulerBounds

/-! # Rigidity of thermal equality up to each pressure interface -/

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


section Cell

variable {D W : Set Space} {V B : Space → Space} {T Φ : Space ≃ₜ Space}

namespace MaterialPath
variable {p γ : ℝ}

theorem heat_zero_closed (a : MaterialPath D T) (w : Chart W V Φ) (s : Side D B)
    (regular : D ⊆ closure (interior D)) (pp : 0 < p) (g : 1 < γ) :
    plasmaHeat D (T.trans Φ) p γ = 0 ↔
      EqOn (density (T.trans Φ)) (fun _ => 1) (closure (Φ '' D)) := by
  have c : ContDiff ℝ 1 (T.trans Φ) := (w.smooth.of_le (by norm_num)).comp a.endpoint.1
  have k := Euler.density_cont c (a.moved_positive w)
  rw [(T.trans Φ).image_closure,a.moved] at k
  have t : Φ '' D ⊆ closure (interior (Φ '' D)) := by
    rw [← Φ.image_interior,← Φ.image_closure]
    exact image_mono regular
  rw [a.heat_zero_ae w s pp g]
  constructor
  · intro h
    exact (Measure.eqOn_of_ae_eq h (k.mono subset_closure) continuousOn_const t).of_subset_closure
      k continuousOn_const subset_closure Subset.rfl
  · intro h
    have md : MeasurableSet (Φ '' D) := Φ.toMeasurableEquiv.measurableSet_image.mpr s.md
    exact (ae_restrict_mem md).mono (fun _ hx => h (subset_closure hx))

theorem heat_zero_jacobian (a : MaterialPath D T) (w : Chart W V Φ) (s : Side D B)
    (regular : D ⊆ closure (interior D)) (pp : 0 < p) (g : 1 < γ) :
    plasmaHeat D (T.trans Φ) p γ = 0 ↔
      ∀ x ∈ closure D, (fderiv ℝ (T.trans Φ) x).det = 1 := by
  rw [a.heat_zero_closed w s regular pp g,← a.moved,← (T.trans Φ).image_closure]
  constructor
  · intro h x hx
    have e := h (mem_image_of_mem (T.trans Φ) hx)
    simpa [density] using e
  · rintro h _ ⟨x,hx,rfl⟩
    simp [density,h x hx]

end MaterialPath
end Cell

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {T S Φ : Space ≃ₜ Space}


namespace Euler

theorem regular_core (v : TraceVacuum l j A M G F) :
    core v.R v.z ⊆ closure (interior (core v.R v.z)) := by
  rw [v.dom.oi.interior_eq]
  exact subset_closure

include u in
theorem regular_annulus :
    core v.S v.w \ core v.R v.z ⊆ closure (interior (core v.S v.w \ core v.R v.z)) := by
  have k : closure (core v.S v.w \ closure (core v.R v.z)) =
      closure (core v.S v.w) \ core v.R v.z := by
    rw [← u.inner,← u.outer,← Ψ.image_closure,← Ψ.image_closure,← image_sdiff Ψ.injective,
      ← image_sdiff Ψ.injective,← Ψ.image_closure]
    exact congrArg (fun s => Ψ '' s) (i.closure_annulus o u.ref.oi u.ref.nest)
  have h : core v.S v.w \ closure (core v.R v.z) ⊆ interior (core v.S v.w \ core v.R v.z) :=
    interior_maximal (sdiff_subset_sdiff_right subset_closure) (v.dom.oo.sdiff isClosed_closure)
  exact (sdiff_subset_sdiff_left subset_closure).trans (k.ge.trans (closure_mono h))

end Euler

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
