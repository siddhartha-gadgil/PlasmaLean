/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySourceActual

/-! # Signed physical source in the approximating kinetic evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Transfer Kernel.Local.Reaction Column.Change
open Average (Spacetime)
open scoped ENNReal

variable {T A L M N W : ℝ} {s : Sensors} {P : Parameters} {b : Calibrated}
    {f : ℝ → Total} {q : Fin 6 → ℝ} {F : Fin 6 → Spacetime → Space → ℝ}


open MaxwellGroup

variable {a : Mild.Source q T (P.loss + Sensors.shift P) M N W
      (Mild.combined P (s.theta b) (s.gain b P))}
    {m : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {R δ : ℝ} {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T}

theorem pulse (r : Mild.Pulse a h m pm k p D δ R x₀ u₀ u f)
    (le : A ≤ T) (box : M + A*N ≤ s.v.M) (fuel : M ≤ P.A)
    (mf : ∀ i, Measurable (Function.uncurry (F i)))
    (rep : ∀ i, Represents T i f (Function.uncurry (F i)))
    (cap : ∀ t ∈ Icc 0 A, ∀ᵐ y ∂Species.ν, y.2.2 ∉ closedBall 0 L → f t y = 0)
    (fast : s.w.χ = Window.alphaGate) (plateau : ∀ p ∈ closedBall (0:Space) L, s.v.χ p = 1) :
    ∃ Q, Law A L s P b F Q ∧ ∀ i, Represents A i (signed (f:=f) a) (Function.uncurry (Q i)) := by
  apply actual a mf _ _ _ cap fast plateau
  · intro i
    exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right le) le_rfl) (rep i)
  · intro t ht
    exact (r.evolution.box t (Icc_subset_Icc_right le ht)).mono
      ((add_le_add_right (mul_le_mul_of_nonneg_right ht.2 a.safe.growth) _).trans box)
  intro t ht
  filter_upwards [r.fuel t (Icc_subset_Icc_right le ht)] with y b
  exact fun l => ⟨(b l).1,(b l).2.trans fuel⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
