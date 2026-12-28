/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCap

/-! # Integrability and kinetic ceiling near the current sheets -/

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

def phase_error (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (Y : Pulse.Exterior.Profile) (i : Fin 6) (t : ℝ) (z : Space) :=
  ∫ p, (r.g i (WithLp.toLp 2 (t,z)) p - Y i (t,p))^2 ∂Average.ν L

theorem phase_error_nonneg (i : Fin 6) (t : ℝ) (z : Space) :
    0 ≤ phase_error r Y i t z := integral_nonneg fun _ => sq_nonneg _

/-- Integrability is needed to sum overlapping balls. The pointwise
bound through a sheet comes directly from the phase ceiling, without
a smoothness assumption on the perturbed data or on the kinetic limit. -/
theorem phase_cap (ref : ReferenceCell a s P 10 L Y V') (N : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Λ tol P₀ R Q : ℝ} {rate : Fin 6 → ℝ → ℝ}
      {pt : (0:ℝ) ≤ 10} (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
      (i : Fin 6) (t : ℝ), Measurable (phase_error r Y i t) ∧
        (∀ z, phase_error r Y i t z ≤ B) := by
  choose M hM using fun i => (ref.compact i).exists_bound_of_continuous
    (ref.smooth i).continuous
  let D := stopBudget P 10 N + ∑ i, |M i|
  refine ⟨(Average.ν L).real univ * D^2,mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _),?_⟩
  intro Λ tol P₀ R Q rate pt r i t
  have h := r.sample.bound i
  constructor
  · unfold phase_error
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    have m : Measurable (fun z : Space × Space => r.g i (WithLp.toLp 2 (t,z.1)) z.2) :=
      h.1.comp (show Measurable (fun z : Space × Space => (WithLp.toLp 2 (t,z.1),z.2))
        by fun_prop)
    have y : Measurable (fun z : Space × Space => Y i (t,z.2)) :=
      (ref.smooth i).continuous.measurable.comp (by fun_prop : Measurable
        (fun z : Space × Space => (t,z.2)))
    exact ((m.sub y).pow_const (2:ℕ)).stronglyMeasurable
  intro z
  have iu : Integrable (fun _ : Space => D^2) (Average.ν L) :=
    integrableOn_const (isCompact_closedBall (0:Space) L).measure_lt_top.ne
  have est (p : Space) :
      (r.g i (WithLp.toLp 2 (t,z)) p - Y i (t,p))^2 ≤ D^2 := by
    rw [← sq_abs,← Real.norm_eq_abs]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have a := h.2 (WithLp.toLp 2 (t,z)) p
    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
    · rw [Real.norm_of_nonneg a.1]; exact a.2
    exact (hM i _).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f:=fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  unfold phase_error
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) iu (ae_of_all _ est)).trans ?_
  rw [integral_const,smul_eq_mul]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
