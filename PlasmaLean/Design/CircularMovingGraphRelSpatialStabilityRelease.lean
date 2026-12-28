/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityNormalized

/-! # Spatially averaged fusion estimates for both pressure regions -/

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

open PhaseData

theorem Both.release {U V : ℝ}
    (est : Both r u (U*Λ^3*tol^2 + V*Λ^2))
    (cfg : Settings s P M P' L c) (h : Column.Shared x y M P')
    (size : P.A+10*N ≤ s.v.M) (pm : 0 ≤ P.A+10*N) (pl : 0 < Λ)
    (tr : Traced r u) (t : ℝ) (ht : t ∈ Icc 0 10) :
    |released v Λ a.p P u t - target v x y t| ≤
      deviation v (eventFactor s a.p P L) U V tol Λ⁻¹ := by
  have fi : volume (scaledInner v Λ) ≠ ⊤ :=
    (measure_lt_top_mono subset_closure (Dilation.scale_compact pl v.dom.ci).measure_lt_top).ne
  have fo : volume (scaledOuter v Λ) ≠ ⊤ :=
    (measure_lt_top_mono subset_closure (Dilation.scale_compact pl v.dom.co).measure_lt_top).ne
  have a := yield_error cfg h.inner size pm fi est.1 tr t ht
  have b := yield_error cfg h.outer size pm
    (ne_top_of_le_ne_top fo (measure_mono sdiff_subset)) est.2 tr t ht
  have i : volume.real (scaledInner v Λ) = Λ^3*volume.real (core v.R v.z) :=
    Dilation.volume_scale pl v.dom.oi.measurableSet
  have o : volume.real (scaledOuter v Λ \ scaledInner v Λ) =
      Λ^3*volume.real (core v.S v.w \ core v.R v.z) :=
    Dilation.volume_scale pl (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet)
  rw [i,one_mul] at a
  rw [o] at b
  have j := add_le_add (normalized pl a) (normalized pl b)
  unfold released target deviation
  rw [add_div,add_sub_add_comm]
  refine (abs_add_le _ _).trans (j.trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left ht.2 (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem pulseVolume_pos (inner : (core v.R v.z).Nonempty) : 0 < pulseVolume v := by
  have a : 0 < volume.real (core v.R v.z) :=
    ENNReal.toReal_pos (v.dom.oi.measure_pos volume inner).ne'
      (measure_lt_top_mono subset_closure v.dom.ci.measure_lt_top).ne
  exact add_pos_of_pos_of_nonneg a (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)

theorem target_strict (inner : (core v.R v.z).Nonempty)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) :
    16.398 * (50 * pulseVolume v) < 17589 * target v x y 10 := by
  have a : 0 < volume.real (core v.R v.z) :=
    ENNReal.toReal_pos (v.dom.oi.measure_pos volume inner).ne'
      (measure_lt_top_mono subset_closure v.dom.ci.measure_lt_top).ne
  have b : 0 ≤ volume.real (core v.S v.w \ core v.R v.z) := ENNReal.toReal_nonneg
  unfold pulseVolume target
  linarith only [mul_lt_mul_of_pos_left x.gain_pair.1 a,
    mul_le_mul_of_nonneg_left y.gain_pair.1.le b]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
