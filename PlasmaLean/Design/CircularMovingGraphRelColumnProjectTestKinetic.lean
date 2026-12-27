/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestPrefix
public import PlasmaLean.Design.CircularMovingGraphRelColumnKineticTested

/-! # The physical planar weak law from a stopped column and product tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {S L C b Z R t e : ℝ} {s : Transfer.Sensors} {P : Parameters}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ} {T : ℕ → ℝ} {f : ℕ → ℝ → Total}
    {d : Calibrated} {rate : Fin 6 → Space → ℝ} {E B : ℝ × ℝ → Space}
    {X Y : ℝ × Space → Space} {x₀ : Total} {l r : Seed (charges e)}

/-- No independent one-dimensional compactness or trace hypothesis.
The lateral symmetry and normal support estimates concern the actual
approximants, and the launch identification concerns the original seeds. -/
theorem sample_kinetic (w : Pulse.Sample T f S L C 0 s P F z g)
    (p : ∀ n, ∀ u ∈ Icc 0 (T n), Parallel (f n u) b)
    (v : ∀ n u, u ∈ Icc 0 (T n) → ∀ᵐ y ∂Species.ν, Z+1+u < |⟪y.1,axis⟫| → f n u y = 0)
    (wide : Z+1+S ≤ b-2) (pb : 2 < b)
    (dom : Z+1 ≤ R) (launchData : ⇑x₀ =ᵐ[Species.ν] init l r axis R Z) (ht : t ∈ Icc 0 S)
    (law : ProductLaw 2 b t e L d P rate X Y (atPoint x₀) g)
    (j : ∀ᵐ x ∂strip t, Cylinder b x.2 →
      X x = E (x.1,x.2 2) ∧ Y x = B (x.1,x.2 2)) :
    Kinetic.Tested t e L d P rate E B (lineLaunch l r Z) (linePhase b g) := by
  apply sample_tested w p v wide ht
  exact law.tested3 pb ht.1 ht.2 (w.regional.cells.mono fun _ k => k.limit) j
    ((lineLaunch_actual dom launchData).mono fun _ a u => a u.1)
    ((sample_off w v wide).filter_mono (ae_mono (strip_mono ht.2)))
    (lineLaunch_vac dom launchData (by linarith [ht.1,ht.2]))

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
