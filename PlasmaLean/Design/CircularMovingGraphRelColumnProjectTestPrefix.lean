/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestLaunch
public import PlasmaLean.Design.CircularMovingGraphPlanarAllFields

/-! # Projection of a stopped kinetic sequence on each closed prefix -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {S L C b Z R M J t e : ℝ} {s : Transfer.Sensors} {P : Parameters}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ} {T : ℕ → ℝ} {f : ℕ → ℝ → Total}
    {d : Calibrated} {rate : Fin 6 → Space → ℝ} {E B : ℝ × ℝ → Space}
    {u₀ : ℝ → Cell} {l r : Seed (charges e)}

theorem strip_mono (a : t ≤ S) : strip t ≤ strip S :=
  Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right a) le_rfl) le_rfl

theorem sample_bounds (w : Pulse.Sample T f S L C 0 s P F z g)
    (p : ∀ n, ∀ t ∈ Icc 0 (T n), Parallel (f n t) b)
    (h : Fits l M J) (j : Fits r M J) (a : J ≤ L) (Z : ℝ) (ht : t ≤ S) :
    Kinetic.Bounds t C L P (lineLaunch l r Z) (linePhase b g) :=
  ((sample_symmetry w p).bounds w.bound (w.regional.cells.mono fun _ k => k.limit)
    (lineLaunch_supported h j a Z)).prefix ht

theorem sample_tested (w : Pulse.Sample T f S L C 0 s P F z g)
    (p : ∀ n, ∀ t ∈ Icc 0 (T n), Parallel (f n t) b)
    (v : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ y ∂Species.ν, Z+1+t < |⟪y.1,axis⟫| → f n t y = 0)
    (wide : Z+1+S ≤ b-2) (ht : t ∈ Icc 0 S)
    (law : Tested3 t e L d P rate E B u₀ g) :
    Kinetic.Tested t e L d P rate E B u₀ (linePhase b g) :=
  law.line ht.1 (((sample_symmetry w p).onDisk w.bound
    (sample_off w v wide)).filter_mono (ae_mono (strip_mono ht.2)))

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
