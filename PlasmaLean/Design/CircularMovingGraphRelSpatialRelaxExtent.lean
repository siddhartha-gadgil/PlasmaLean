/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxLaunch

/-! # Uniform geometric envelope for moments on the collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)

variable {r} {V₀ E₀ : ℝ} (w : Window) (n : ℕ) (E : Space)

def extent (B M V₀ : ℝ) :=
  V₀ * (B * (volume.real (closedBall (0:Space) (2*w.R)) * (M*‖E‖)))

theorem Budget.moment_le (j : Budget r V₀ E₀) (q : Probe a B) (pb : 0 ≤ B)
    (sub : tsupport a ⊆ collar d.v Λ 23) (pm : 0 ≤ P.A+10*N) (i : Fin 6) (t : ℝ) :
    |moment i a (w.component n (masses i) E) r.cells t| ≤
      extent w E B (P.A+10*N) V₀ * w.ρ^n * Λ^2 := by
  rw [← Real.norm_eq_abs, moment]
  have m := product_bound (r.traces.box t) q pb i (w.component_bound n (masses_pos i) E)
    (D:=2*w.R) (fun p h => w.component_large n h.le)
  refine (support_bound (collar_compact d.v j.size 23) ?_ m).trans ?_
  · intro z hz
    rw [image_eq_zero_of_notMem_tsupport (mt (@sub z) hz),zero_mul]
  have := w.ratio.1
  refine (mul_le_mul_of_nonneg_right j.measure (by positivity)).trans ?_
  unfold extent
  exact le_of_eq (by ring)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
