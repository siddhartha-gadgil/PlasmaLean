/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityReading

/-! # Closed-time estimates for activated reaction rates -/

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

open Rel.Transfer

/-- Mean-square control before any cancellation between different
positions. -/
structure Error (D : Set Space) (B : ℝ) (f : Space → ℝ) : Prop where
  mem : MemLp f 2 (volume.restrict D)
  square : (∫ z in D, (f z)^2) ≤ B

theorem CellsClose.observe {D : Set Space} {B t : ℝ}
    (h : CellsClose u V' D t B) (m : StronglyMeasurable (u t))
    {F : Cell → ℝ} {C : ℝ≥0} (p : LipschitzWith C F) :
    Error D ((C:ℝ)^2 * B) (fun x => F (u t x) - F (V' t)) := by
  let f := fun x => F (u t x) - F (V' t)
  have a : StronglyMeasurable f := (p.continuous.comp_stronglyMeasurable m).sub
    stronglyMeasurable_const
  have j := h.1.const_mul ((C:ℝ)^2)
  have e : ∀ x, (f x)^2 ≤ (C:ℝ)^2 * ‖u t x - V' t‖^2 := by
    intro x
    rw [← mul_pow,← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (p.norm_sub_le _ _) _
  have i : IntegrableOn (fun x => (f x)^2) D := by
    refine j.mono' (a.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact e x
  refine ⟨(memLp_two_iff_integrable_sq a.aestronglyMeasurable).mpr i,
    (integral_mono_ae i j (ae_of_all _ e)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)

/-- This includes the event count, incoming fuel energy and energy of
the produced particles for their respective collision observables. -/
theorem observable {n : ℝ} {z : Rel.Kernel.Zone a c n} {p : Inventory z}
    (cfg : Settings s P M P' L c) (h : p.Cover M P') (size : P.A+10*N ≤ s.v.M)
    {D : Set Space} {B : ℝ} (est : Resolved r u p.profile p.cell D B)
    (tr : Traced r u) {W : Space × Space → ℝ} {Z : ℝ} (o : Observable P W Z)
    (t : ℝ) (ht : t ∈ Icc 0 10) :
    Error D ((cost s a.p P Z:ℝ)^2 * (Species.μ.real (allSlots L)*(6*B)))
      (fun x => rawGate a.p (u t x) * rawScore P W (u t x) -
        rawGate a.p (p.cell t) * rawScore P W (p.cell t)) := by
  have m : StronglyMeasurable (u t) :=
    tr.meas.comp_measurable (measurable_const.prodMk measurable_id)
  have k := (est.cells t ht).observe m (reading_lip o s a.p)
  simp only [fun x => reading_eq (actual cfg size tr t x) a.p W,
    reading_eq (reference cfg h ht) a.p W] at k
  exact k

/-- The raw event rate of the actual pulse is compared directly with
the burn rate from the homogeneous plasma model. -/
theorem events {n : ℝ} {z : Rel.Kernel.Zone a c n} {p : Inventory z}
    (cfg : Settings s P M P' L c) (h : p.Cover M P') (size : P.A+10*N ≤ s.v.M)
    {D : Set Space} {B : ℝ} (est : Resolved r u p.profile p.cell D B)
    (tr : Traced r u) (t : ℝ) (ht : t ∈ Icc 0 10) :
    Error D ((cost s a.p P 1:ℝ)^2 * (Species.μ.real (allSlots L)*(6*B)))
      (fun x => Operation.events a.p P (u t x) - n*(Rel.Kernel.rates z.fit a.ht z.d).rate t) := by
  rw [← Operation.reference_events p cfg.hc cfg.hq ht]
  exact observable cfg h size est tr (observable_one P) t ht

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
