/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPair

/-! # Nonlinear field energy on unit balls intersecting either current sheet -/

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

/-- Squared local error all the way through a pressure jump. Only
the current ceiling and the initial field bound enter. -/
theorem field_cap {C : ℝ} (bd : LaunchCap.Bounds v H C) (s : Sensors) (e L : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Λ tol P₀ R N Q : ℝ} {P : Parameters}
      {rate : Fin 6 → ℝ → ℝ} {pt : (0:ℝ) ≤ 10}
      (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol) (b : Space)
      (t : ℝ), t ∈ Icc (0:ℝ) 10 → ‖localization b 1 (field r t - (r.run 0).u₀)‖^2 ≤ B := by
  let V := Real.sqrt (volume.real (ball (0:Space) 11))
  let K := CapLocal.ceiling (charges e) s.v.M L
  have pv : 0 ≤ V := Real.sqrt_nonneg _
  have pk : 0 ≤ K := CapLocal.ceiling_pos _ s.v.mp _
  refine ⟨(V*C + 10*(V*K) + V*C)^2,sq_nonneg _,?_⟩
  intro Λ tol P₀ R N Q P rate pt r b t ht
  have j : IntervalIntegrable (fun u => -r.J u) volume 0 t :=
    r.law.timeInt.neg.intervalIntegrable
  have f := finite_speed_forced b (1+t) (r.run 0).u₀ ht.1 j
  rw [add_sub_cancel_right] at f
  have a {d : ℝ} (l : d ≤ 11) : ‖localization b d (r.run 0).u₀‖ ≤ V*C := by
    have a := CapLocal.local_cap b l bd.pos (bd.initial (r.run 0).nominal)
    rw [Measure.addHaar_real_ball_center] at a
    exact a
  have bound : (∫ u in (0:ℝ)..t, ‖localization b (1+t-u) (-r.J u)‖) ≤ 10*(V*K) := by
    calc
      _ ≤ ∫ _ in (0:ℝ)..t, V*K := by
        rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
        refine integral_mono_ae (localized_int b (1+t) j).1
          (integrableOn_const measure_Ioc_lt_top.ne) ?_
        have m := Measure.restrict_mono (Ioc_subset_Ioc_right (b:=(0:ℝ)) ht.2) (μ:=volume) le_rfl
        filter_upwards [ae_mono m r.law.current,ae_mono m
          (r.law.dynamics.current_ceiling masses_pos),ae_restrict_mem measurableSet_Ioc]
          with u hu hq h
        rw [map_neg,norm_neg]
        have a := CapLocal.local_cap b (show 1+t-u ≤ 11 by linarith [ht.2,h.1]) pk
          (U:=r.J u) (by filter_upwards [hu,hq] with x hx hy; rw [hx]; exact hy)
        rw [Measure.addHaar_real_ball_center] at a
        exact a
      _ ≤ _ := by
        rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right ht.2 (mul_nonneg pv pk)
  rw [map_sub]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sub_le ..).trans
    (add_le_add (f.trans (add_le_add (a (by linarith [ht.2])) bound)) (a (by norm_num)))

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
