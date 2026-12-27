/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitActual

/-! # Moving observation centers and momentum cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

open Average (Spacetime)

variable {T L : ℝ} {K : Set Spacetime}

/-- Transport an a.e. phase constraint from the full time slab to a patch
whose spatial center may vary along the sequence. -/
theorem translated_ae (c : Space) (sub : K ⊆ Mild.Pulse.slab T)
    {Q : Spacetime × Space → Prop}
    (a : ∀ᵐ z ∂(volume.restrict (Mild.Pulse.slab T)).prod (Average.ν L), Q z) :
    ∀ᵐ z ∂(volume.restrict K).prod (Average.ν L), Q (Mild.Pulse.move c z.1,z.2) := by
  have p : MeasurePreserving (Mild.Pulse.move c) volume volume :=
    measurePreserving_add_right volume (Mild.Pulse.offset c)
  have d := p.prod (MeasurePreserving.id (Average.ν L))
  rw [Measure.restrict_prod_eq_prod_univ] at a ⊢
  have t : MapsTo (Prod.map (Mild.Pulse.move c) (id : Space → Space)) (K ×ˢ univ)
      (Mild.Pulse.slab T ×ˢ univ) := by
    intro z l
    refine ⟨?_,mem_univ _⟩
    change Mild.Pulse.move c z.1 ∈ Mild.Pulse.slab T
    simpa [Mild.Pulse.slab,Mild.Pulse.move,Mild.Pulse.offset] using sub l.1
  exact (d.quasiMeasurePreserving.restrict t).ae a

/-- The canonical zero-extended cell of a translated representative
is exactly the pulse cell at the translated spatial position. -/
theorem translated_pulse_cell {f : ℝ → Total} {F : Fin 6 → Spacetime → Space → ℝ}
    (r : ∀ i, Mild.Pulse.Represents T i f (Function.uncurry (F i)))
    (cap : ∀ t ∈ Icc 0 T, ∀ᵐ y ∂Flight.Species.ν, y.2.2 ∉ closedBall 0 L → f t y = 0)
    (c : Space) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      cellsOf L (fun i z => F i (Mild.Pulse.move c z)) (WithLp.toLp 2 (t,x)) =
        atPoint (f t) (x+c) := by
  filter_upwards [pulse_cell r cap] with t h
  filter_upwards [(measurePreserving_add_right volume c).quasiMeasurePreserving.ae h] with x e
  have d : Mild.Pulse.move c (WithLp.toLp 2 (t,x)) = WithLp.toLp 2 (t,x+c) := by
    rw [Mild.Pulse.move,Mild.Pulse.offset,← WithLp.toLp_add]
    simp
  change cellsOf L F (Mild.Pulse.move c (WithLp.toLp 2 (t,x))) = _
  rw [d]
  exact e

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
