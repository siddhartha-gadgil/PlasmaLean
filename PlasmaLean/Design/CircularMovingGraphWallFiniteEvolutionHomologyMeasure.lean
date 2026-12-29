/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyRadius
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyPulse

/-! # Quantitative volume change and its sign at every pair of pulse times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

open Stress

variable {τ b : ℝ} (w : Device τ b) {ρ σ ε η k L T t s : ℝ} {φ : Space → ℝ}
    {P : ℝ → Space ≃ₜ Space}


variable {w}

theorem Pulse.radial_map (h : Pulse w ρ σ T ε η k P) (ht : t ∈ Icc 0 T) :
    RadialMap (core w.v.R w.v.z) k P t :=
  ⟨lt_of_lt_of_le (by norm_num) (h.scale _ ht),fun _ hx => (h.dilation t ht _ hx).1⟩

theorem Pulse.delta (h : Pulse w ρ σ T ε η k P)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    volume.real (P t '' core w.v.R w.v.z) - volume.real (P s '' core w.v.R w.v.z) =
      k * (t-s) * (a k t ^ 2 + a k t * a k s + a k s ^ 2) * volume.real (core w.v.R w.v.z) := by
  rw [h.volume_eq t ht,h.volume_eq s hs]
  unfold a
  ring

theorem Pulse.sign (h : Pulse w ρ σ T ε η k P)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    volume.real (P s '' core w.v.R w.v.z) < volume.real (P t '' core w.v.R w.v.z) ↔
      0 < k * (t-s) := by
  have y := (h.radial_map ht).scale
  have z := (h.radial_map hs).scale
  rw [← sub_pos,h.delta ht hs,mul_pos_iff_of_pos_right (volume_pos w.wall),
    mul_pos_iff_of_pos_right (by positivity)]

theorem Pulse.volume_bound (h : Pulse w ρ σ T ε η k P)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    |k| * |t-s| * (3/4) * volume.real (core w.v.R w.v.z) ≤
      |volume.real (P t '' core w.v.R w.v.z) - volume.real (P s '' core w.v.R w.v.z)| := by
  have y := h.scale _ ht
  have z := h.scale _ hs
  have j : 3/4 ≤ a k t ^ 2 + a k t * a k s + a k s ^ 2 := by
    have p : (0:ℝ) ≤ 1/2 := by norm_num
    linarith only [pow_le_pow_left₀ p y 2,pow_le_pow_left₀ p z 2,
      mul_le_mul y z p (p.trans y)]
  have v := volume_pos w.wall
  rw [h.delta ht hs,abs_mul,abs_mul,abs_mul,abs_of_pos v,abs_of_pos
    (lt_of_lt_of_le (by norm_num) j)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j (by positivity)) v.le

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
