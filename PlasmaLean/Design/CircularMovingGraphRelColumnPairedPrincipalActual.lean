/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedPrincipalLimit

/-! # Convergence of the principal term for the realized kinetic solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Absorption

open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal

variable {T η P₀ Λ : ℝ} {S : Set Y} {W W' : ℝ → Y × Y → ℝ}
    {e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}

namespace Test

variable (a : Test T η P₀ Λ S W W')
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
include a src

theorem principal_actual (i : Fin 6) (α : ℝ) :
    Integrable (fun z : ℝ × Y × Y =>
      principal α η (W z.1) (W' z.1) (speciesFlow r i z.1)
        (speciesPhase r i z.1) (slice (Q i) z.1) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) :=
  a.principal_integrable α (confined_flow r i) (confined_phase r i)
    (confined_source r src i)

theorem principal_smoothed (i : Fin 6) (α : ℝ) {u v : ℝ} (p : 0 < u) (q : 0 < v) :
    Integrable (fun z : ℝ × Y × Y =>
      principal α η (W z.1) (W' z.1) (speciesFlow r i z.1)
        (averaged r i u v z.1) (sweep (slice (Q i) z.1) (rectangle u v)) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) :=
  a.principal_integrable α (confined_flow r i) (confined_average r i p q)
    ((confined_source r src i).smooth (rectangle_smooth _ _).continuous (rectangle_compact p q))

/-- Strong convergence at every fixed positive two-point separation.
The kernel sequence may be the one chosen to control angular dissipation. -/
theorem principal_path (i : Fin 6) (α : ℝ) (b : Translate.ScalePath) :
    Tendsto (fun j => ∫ t in Ioc 0 T, ∫ x,
      |principal α η (W t) (W' t) (speciesFlow r i t)
        (averaged r i (b.a j*b.δ j) (b.δ j) t) (sweep (slice (Q i) t) (b.k j)) x -
       principal α η (W t) (W' t) (speciesFlow r i t)
        (speciesPhase r i t) (slice (Q i) t) x|) atTop (𝓝 0) := by
  have p (j : ℕ) := mul_pos (b.window j).1 (b.positive j)
  apply a.principal_l1 r.pt.le α (confined_flow r i) (confined_phase r i)
    (confined_source r src i) (fun j => confined_average r i (p j) (b.positive j))
    (fun j => (confined_source r src i).smooth (rectangle_smooth _ _).continuous
      (rectangle_compact (p j) (b.positive j)))
  · simpa only [pow_one,Translate.ScalePath.k,averaged] using b.phase r i a.compact (Or.inl rfl)
  simpa only [pow_one,Translate.ScalePath.k] using b.source src i a.compact (Or.inl rfl)

theorem principal_limit (i : Fin 6) (α : ℝ) (b : Translate.ScalePath) :
    Tendsto (fun j => ∫ t in Ioc 0 T, ∫ x,
      principal α η (W t) (W' t) (speciesFlow r i t)
        (averaged r i (b.a j*b.δ j) (b.δ j) t) (sweep (slice (Q i) t) (b.k j)) x)
      atTop (𝓝 (∫ t in Ioc 0 T, ∫ x,
        principal α η (W t) (W' t) (speciesFlow r i t)
          (speciesPhase r i t) (slice (Q i) t) x)) := by
  refine paired_integral_limit
    (F:=fun j t => principal α η (W t) (W' t) (speciesFlow r i t)
      (averaged r i (b.a j*b.δ j) (b.δ j) t) (sweep (slice (Q i) t) (b.k j)))
    (G:=fun t => principal α η (W t) (W' t) (speciesFlow r i t)
      (speciesPhase r i t) (slice (Q i) t)) ?_
    (a.principal_actual r src i α) (a.principal_path r src i α b)
  exact fun j => a.principal_smoothed r src i α
    (mul_pos (b.window j).1 (b.positive j)) (b.positive j)

end Test

end Absorption
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
