/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySlots

/-! # Summing the six kinetic discrepancies at a regular time -/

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

theorem homogeneous_reg (ref : ReferenceCell a s P 10 L Y V') :
    ∃ C : ℝ, ∀ t, Measurable (homogeneous Y t) ∧ ∀ z, ‖homogeneous Y t z‖ ≤ C := by
  choose M hM using fun i => (ref.compact i).exists_bound_of_continuous
    (ref.smooth i).continuous
  refine ⟨∑ i, |M i|,?_⟩
  intro t
  constructor
  · have m : Measurable (fun y : Species.Momentum => Y y.1 (t,y.2)) :=
      measurable_from_prod_countable_right fun i => (ref.smooth i).continuous.measurable.comp
        (measurable_const.prodMk measurable_id)
    exact m.comp measurable_snd
  intro z
  exact (hM z.2.1 _).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f:=fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ _)))

theorem homogeneous_lp (ref : ReferenceCell a s P 10 L Y V')
    {D : Set Space} (fd : volume D ≠ ⊤) (t : ℝ) :
    MemLp (homogeneous Y t) 2 (slabMeasure D L) := by
  have := slab_finite fd L
  obtain ⟨C,h⟩ := homogeneous_reg ref
  exact (memLp_const C).mono' (h t).1.aestronglyMeasurable (ae_of_all _ (h t).2)

/-- The simultaneous species bounds imply a single estimate in the
Hilbert space used to extract a trace at every time. -/
theorem six (ref : ReferenceCell a s P 10 L Y V')
    {D : Set Space} (fd : volume D ≠ ⊤) {t B : ℝ} {f : Phase → ℝ}
    (mf : MemLp f 2 ν) (eq : ∀ᵐ x, ⇑(stateAt L r.g t x) =ᵐ[Species.μ] fun y => f (x,y))
    (est : ∀ i : Fin 6, IntegrableOn (phase_error r Y i t) D ∧
      (∫ z in D, phase_error r Y i t z) ≤ B) :
    (∫ z, (f z - homogeneous Y t z)^2 ∂slabMeasure D L) ≤ 6 * B := by
  have m := (mf.restrict (D ×ˢ allSlots L)).sub (homogeneous_lp ref fd t)
  have i := (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mp m
  change Integrable (fun z => (f z - homogeneous Y t z)^2) (slabMeasure D L) at i
  rw [expanded] at i ⊢
  rw [integral_prod _ i]
  have a : (∫ z in D, ∑ i, phase_error r Y i t z) ≤ 6 * B := by
    rw [integral_finsetSum _ (fun i _ => (est i).1)]
    exact (Finset.sum_le_sum (fun j _ => (est j).2)).trans_eq (by simp)
  refine le_trans (le_of_eq ?_) a
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae eq,i.prod_right_ae] with x hx ix
  rw [integral_prod _ ix,integral_count]
  refine Finset.sum_congr rfl ?_
  intro j _
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (species_ae hx j),slot r (WithLp.toLp 2 (t,x)) j]
    with p hp hq
  rw [← hp]
  change (cellsOf L r.g (WithLp.toLp 2 (t,x)) (j,p) - _)^2 = _
  rw [hq]
  rfl

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
