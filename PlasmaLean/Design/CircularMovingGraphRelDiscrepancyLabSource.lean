/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLabSpin

/-! # Spacetime evaluation of the physical collision source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Lab
open Column Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer Sample Transport

variable {S T t L C R e r : ℝ} {g Q : SpaceSlots} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total}
    {a : ℕ → Space} {s : Sensors} {P : Parameters} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {z : ℕ → ℕ} {d : Calibrated} {D : Set Space} {b : Space}
    {rate : Fin 6 → ℝ → ℝ} {U : Spacetime → Values} {ψ : ℝ × Space → ℝ}
    {j : Species.Momentum → ℝ} {χ : Space → ℝ} {init : Space → Cell}
    {H : Space → Space} {Y : Space → MaxwellGroup.Fiber} {G : Species.Phase → ℝ}
    {V : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}

theorem law_slice (h : ∀ i, LimitBox C (g i)) (x : ℝ × Space) (p : Kinetic.Probe j)
    (u : Law S L s P d (cropped L g) Q)
    (eq : ∀ i, ∀ᵐ v, Q i (WithLp.toLp 2 x) v =
      rawLaw d P (cellsOf L (cropped L g) (WithLp.toLp 2 x)) (i,v)) :
    slice (lawPart Q (Column.tensor ψ j)) x =
      Kinetic.sourceMoment d P j (cellsOf L g (WithLp.toLp 2 x)) * ψ x := by
  rw [cropped_cells L h] at eq
  let A := fun y : Species.Momentum => Q y.1 (WithLp.toLp 2 x) y.2 * j y
  obtain ⟨B,_,b⟩ := u.bound
  have i : Integrable A Species.μ := by
    have m : Measurable A := measurable_from_prod_countable_right fun i =>
      (u.meas i).of_uncurry_left.mul (p i).1.continuous.measurable
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun i => ?_,integrable_count_iff.mpr (hasSum_fintype _).summable⟩
    exact ((p i).1.continuous.integrable_of_hasCompactSupport (p i).2).bdd_mul
      (u.meas i).of_uncurry_left.aestronglyMeasurable
      (ae_of_all _ (b i (WithLp.toLp 2 x)))
  have v : Kinetic.sourceMoment d P j (cellsOf L g (WithLp.toLp 2 x)) = ∫ y, A y ∂Species.μ := by
    apply integral_congr_ae
    apply all_species_ae
    intro i
    filter_upwards [eq i] with v b
    change _ * j (i,v) = Q i (WithLp.toLp 2 x) v * j (i,v)
    rw [b]
  rw [v,integral_prod _ i,integral_count,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with v
  change Q i (WithLp.toLp 2 x) v * (ψ x * j (i,v)) =
    Q i (WithLp.toLp 2 x) v * j (i,v) * ψ x
  ring

theorem law_amount (w : Sample τ f S L C a s P F z g)
    (l : Localized t D χ j ψ) (c : IsCompact D) (lt : t ∈ Ioo 0 S)
    (fast : s.w.χ = Rel.Transfer.Window.alphaGate)
    (plateau : ∀ y ∈ closedBall (0:Space) L, s.v.χ y = 1)
    (u : Law S L s P d (cropped L g) Q)
    (o : ∀ i y p, p ∉ closedBall (0:Space) R → Q i y p = 0) :
    amount t R D (lawPart Q (Column.tensor ψ j)) =
      ∫ r in (0:ℝ)..t, lawMoment s d P L g (Column.tensor ψ j) r := by
  obtain ⟨i,b⟩ := tensor_source w d lt fast plateau l.probe l.smooth.continuous l.compact
  rw [b,Column.strip,integral_prod _ i,iterated c (law_int l c u R) (law_off l c o)]
  apply integral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right lt.2.le) le_rfl)
    (slab_iterated u.eq)] with r hr
  apply integral_congr_ae
  filter_upwards [hr] with y hy
  exact law_slice w.bound (r,y) l.probe u hy

end Lab

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
