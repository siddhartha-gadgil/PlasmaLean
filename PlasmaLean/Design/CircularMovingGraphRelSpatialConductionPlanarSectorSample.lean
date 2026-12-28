/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorLine

/-! # Normal samples of the physical three-dimensional current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}

def normalColumn (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (R : ℝ) (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : AnglePoint) (t : ℝ) :=
  columnTest R (density r t) (Λ • movedPoint Ψ j q)
    (outward Ψ j q) (outward Ψ j q)

variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)

theorem normalColumn_meas (a : PhysicalFace Ψ j) (R : ℝ) :
    Measurable (Function.uncurry (normalColumn r R Ψ j)) := by
  have k := blur_meas (density_meas r)
  let z (y : (AnglePoint × ℝ) × ℝ) :=
    Λ • movedPoint Ψ j y.1.1 + y.2 • outward Ψ j y.1.1
  have c : Continuous z :=
    ((continuous_const (y := Λ)).smul (a.point.comp (continuous_fst.comp continuous_fst))).add
      (continuous_snd.smul (a.normal.comp (continuous_fst.comp continuous_fst)))
  have u : Measurable (fun y : (AnglePoint × ℝ) × ℝ =>
      ⟪blur (density r y.1.2) (z y),outward Ψ j y.1.1⟫) := by
    have b : Continuous (fun y : Space × Space => ⟪y.1,y.2⟫) := continuous_fst.inner continuous_snd
    exact b.measurable.comp ((k.comp
      ((measurable_snd.comp measurable_fst).prodMk c.measurable)).prodMk
        (a.normal.measurable.comp (measurable_fst.comp measurable_fst)))
  let g (y : AnglePoint × ℝ) (i : ℝ) :=
    ⟪blur (density r y.2) (z (y,i)),outward Ψ j y.1⟫
  have m : Measurable (Function.uncurry g) := u
  exact m.stronglyMeasurable.integral_prod_right.measurable

theorem normalColumn_bound (a : PhysicalFace Ψ j) (R : ℝ) (q : AnglePoint) (t : ℝ) :
    ‖normalColumn r R Ψ j q t‖ ≤ densityCap ε par N L * volume.real (Icc (-R) R) := by
  apply (columnTest_bound (density_le r t) R _ _ _).trans
  rw [a.norm_out,mul_one]

theorem normalColumn_integrable (a : PhysicalFace Ψ j) (R T : ℝ) (q : AnglePoint) :
    IntegrableOn (normalColumn r R Ψ j q) (Ioc 0 T) := by
  have m := (normalColumn_meas r a R).comp
    (show Measurable (fun t : ℝ => (q,t)) by fun_prop)
  exact Integrable.of_bound m.aestronglyMeasurable _ (.of_forall (normalColumn_bound r a R q))


end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
