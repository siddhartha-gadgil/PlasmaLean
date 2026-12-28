/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakPulse

/-! # Transferring tighter momentum support through kinetic sampling -/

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


namespace Peak

open Rel.Transfer.Sensors (shift)
open Pulse.Every PathCap
variable {X C C₀ : ℝ}
variable {w : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

theorem Late.rep (late : Late w C) (i : Fin 6) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, ∀ᶠ n in atTop, ∀ᵐ p : Space,
      C < ‖p‖ →
      Rel.Kernel.Local.Reaction.centered w.Y (fun _ => 0) w.z i n (WithLp.toLp 2 (t,x)) p = 0 := by
  have j : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, ∀ᵐ p : Space,
      C < ‖p‖ →
      Rel.Kernel.Local.Reaction.centered w.Y (fun _ => 0) w.z i n (WithLp.toLp 2 (t,x)) p = 0 := by
    filter_upwards [late,w.sample.mono.tendsto_atTop.eventually w.full] with n cost stop
    have u := w.sample.represents i (w.z n)
    rw [stop] at u
    filter_upwards [u,ae_restrict_mem measurableSet_Ioc] with t ht tm
    filter_upwards [ht,Measure.ae_ae_of_ae_prod (cost t (Ioc_subset_Icc_self tm))] with x hx h
    filter_upwards [hx,species_ae h i] with p hp k h'
    simp only [Rel.Kernel.Local.Reaction.centered,Pulse.move,show Pulse.offset 0 = 0 from rfl,add_zero]
    exact hp.trans (k h')
  obtain ⟨N,h⟩ := eventually_atTop.1 j
  filter_upwards [ae_all_iff.mpr (fun n : Set.Ici N => h n n.property)] with t ht
  filter_upwards [ae_all_iff.mpr ht] with x hx
  exact eventually_atTop.2 ⟨N,fun n hn => hx ⟨n,hn⟩⟩

theorem Late.sample (late : Late w C) (i : Fin 6) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      ∀ᵐ p ∂Average.ν L, C < ‖p‖ → w.g i (WithLp.toLp 2 (t,x)) p = 0 := by
  let φ (p : Space) := min 1 (max 0 (‖p‖-C))
  filter_upwards [late.rep i,w.sample.allTimes] with t h q
  filter_upwards [h,q] with x j hx
  let y := WithLp.toLp 2 (t,x)
  have c : Continuous φ := by unfold φ; fun_prop
  have z : Rel.Kernel.Local.average (Average.ν L) φ (w.g i) y = 0 := by
    apply tendsto_nhds_unique (hx i φ c)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [j] with n hn
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hn] with p hp
    by_cases a : C < ‖p‖
    · rw [hp a,mul_zero]; rfl
    rw [show φ p = 0 by unfold φ; simp [max_eq_left (sub_nonpos.mpr (not_lt.mp a))],zero_mul]; rfl
  have pr := (w.sample.bound i).2 y
  have m' : Measurable (w.g i y) := (w.sample.bound i).1.comp ((measurable_const (a:=y)).prodMk measurable_id)
  have : IsFiniteMeasure (Average.ν L) := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have pos (p : Space) : 0 ≤ φ p := by unfold φ; positivity
  have int : Integrable (fun p => φ p * w.g i y p) (Average.ν L) := by
    apply Integrable.of_bound (c.measurable.mul m').aestronglyMeasurable (stopBudget P T N)
    filter_upwards with p
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (pos p) (pr p).1)]
    exact (mul_le_of_le_one_left (pr p).1 (min_le_left _ _)).trans (pr p).2
  filter_upwards [(integral_eq_zero_iff_of_nonneg
    (fun p => mul_nonneg (pos p) (pr p).1) int).mp z] with p hp h
  exact (mul_eq_zero.mp hp).resolve_left (ne_of_gt (lt_min zero_lt_one
    (lt_max_of_lt_right (sub_pos.mpr h))))


end Peak
end Stability
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
