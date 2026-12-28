/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityLower
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityClosure

/-! # The six-slot phase norm on a spatial region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

/-- Restrict both position and momentum, retaining all six species. -/
abbrev slabMeasure (D : Set Space) (L : ℝ) := ν.restrict (D ×ˢ allSlots L)

theorem slab_finite {D : Set Space} (fd : volume D ≠ ⊤) (L : ℝ) :
    IsFiniteMeasure (slabMeasure D L) := by
  constructor
  rw [slabMeasure,Measure.restrict_apply_univ,show ν = volume.prod Species.μ from rfl,
    Measure.prod_prod]
  exact (ENNReal.mul_ne_top fd (allSlots_finite L)).lt_top

theorem expanded (D : Set Space) (L : ℝ) :
    slabMeasure D L =
      (volume.restrict D).prod ((Measure.count : Measure (Fin 6)).prod (Average.ν L)) := by
  unfold Average.ν
  conv_rhs =>
    enter [2]
    rw [← Measure.restrict_univ (μ:=(Measure.count : Measure (Fin 6))),Measure.prod_restrict]
  rw [Measure.prod_restrict]
  rfl

def homogeneous (Y : Pulse.Exterior.Profile) (t : ℝ) (z : Phase) :=
  Y z.2.1 (t,z.2.2)

/-- The restriction of the actual limit cell agrees slotwise with the
representative in the phase estimate, even at arbitrary space-time points. -/
theorem slot (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (z : Spacetime) (i : Fin 6) :
    (fun p => cellsOf L r.g z (i,p)) =ᵐ[Average.ν L] r.g i z := by
  let f := fun i => r.g i z
  have m : Measurable (Function.uncurry f) :=
    measurable_from_prod_countable_right fun j => (r.sample.bound j).1.of_uncurry_left
  have c : IntegrableOn (Function.uncurry f) (allSlots L) Species.μ := by
    have a : IntegrableOn (fun _ => stopBudget P 10 N) (allSlots L) Species.μ :=
      integrableOn_const (allSlots_finite L)
    refine a.mono' m.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have b := (r.sample.bound y.1).2 z y.2
    exact (Real.norm_of_nonneg b.1).trans_le b.2
  have ms : MeasurableSet (allSlots L) := MeasurableSet.univ.prod measurableSet_closedBall
  have j : Integrable (crop L (Function.uncurry f)) Species.μ :=
    (integrable_indicator_iff ms).mpr c
  have h : ⇑(cellsOf L r.g z) =ᵐ[Species.μ] crop L (Function.uncurry f) := by
    rw [cellsOf,cellOf,dite_eq_left j]
    exact j.coeFn_toL1
  filter_upwards [ae_restrict_of_ae (species_ae h i),
    ae_restrict_mem measurableSet_closedBall] with p g l
  rw [g,crop,indicator_of_mem (show (i,p) ∈ allSlots L from ⟨mem_univ _,l⟩)]
  rfl

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
