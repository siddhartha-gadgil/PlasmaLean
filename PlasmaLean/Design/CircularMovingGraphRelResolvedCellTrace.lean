/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCellChoice

/-! # The selected pointwise trace satisfies every weak kinetic identity -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial MeteredRun LocalEnergy

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem cells_traced (cover : Covers b y) (g : d.evolution.Traced z)
    (sg : Sample.Singular L rate) : d.evolution.Traced (d.cells y z) := by
  have h := d.cells_bound cover g sg
  have i := d.cells_ae cover g sg
  refine ⟨d.cells_meas y g,fun t a => (h t a).1,fun t a => (h t a).2.1,
    fun t a => (h t a).2.2.1,fun t a => (h t a).2.2.2,?_,?_,?_⟩
  · have eq : Function.uncurry (d.cells y z) =ᵐ[(volume.restrict (Ioc (0:ℝ) 10)).prod volume]
        Function.uncurry z := by
      have m := measurableSet_eq_fun ((d.cells_meas y g).dist g.meas).measurable
        (measurable_const (a:=(0:ℝ)))
      simp only [dist_eq_zero] at m
      exact (Measure.ae_prod_iff_ae_ae m).mpr (Eventually.of_forall i)
    exact eq.trans g.ae
  · exact g.slices.mono fun t e => (i t).trans e
  · intro t ht φ p q
    refine Eq.trans (integral_congr_ae ?_) (g.trace t ht φ p q)
    filter_upwards [i t] with a k
    rw [k]

/-- Pointwise at launch as a momentum distribution, at every location. -/
theorem launched (y : Zone v.a c 0.9) (z : ℝ → Space → Cell) (a : Space) :
    ⇑(d.cells y z 0 a) =ᵐ[Species.μ] fun p => launch x e (J.state w Λ (S (w/Λ))) (a,p) := by
  rw [d.cells_initial]
  exact d.origin_ae a

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
