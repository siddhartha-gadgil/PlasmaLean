/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeTarget

/-! # A single velocity window controls every secant response -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {F : Probe} {s r : ℝ}

theorem aligned_secant (m : Trajectory D (beginAt u) (endAt u) (path u))
    (b : Aligned v δ u) (k : 0 < s) (l : beginAt u < t) (j : t+s ≤ endAt u) :
    ‖secant s (path u) t - v‖ ≤ δ := by
  have e := lt_add_of_pos_right t k
  have z := bounded_intervals m b (show t ∈ Icc (beginAt u) (endAt u) from ⟨l.le,e.le.trans j⟩)
    (show t+s ∈ Icc (beginAt u) (endAt u) from ⟨l.le.trans e.le,j⟩) e.le
  rw [add_sub_cancel_left] at z
  have p : secant s (path u) t - v =
      s⁻¹ • ((path u (t+s) - path u t) - s • v) := by
    rw [smul_sub,inv_smul_smul₀ k.ne']
    rfl
  rw [p,norm_smul,Real.norm_of_nonneg (inv_pos.mpr k).le,inv_mul_le_iff₀ k,mul_comm]
  exact z

theorem aligned_cost (m : Trajectory D (beginAt u) (endAt u) (path u))
    (b : Aligned v δ u) (k : 0 < s) (d : 0 ≤ δ) (F : Probe) :
    ‖cost F s u - frozen F v u‖ ≤ F.scale * δ * age u + 2 * F.bound * s := by
  apply remainder m.order k.le (run_at F s u) (constant_at F v u)
    (fun _ => F.bounded _) (fun _ => F.bounded _) (mul_nonneg F.l0 d)
  intro t e j
  exact (F.speed _ _ _).trans (mul_le_mul_of_nonneg_left (aligned_secant m b k e j) F.l0)

theorem Basic.near (q : Basic D y i h μ)
    (z : Around i h v δ) (F : Probe) (d : 0 ≤ δ) (k : 0 < s) :
    ‖expect F s μ - ∫ u, Tree.frozen F v u ∂μ‖ ≤
      F.scale * δ * Windows.occupancy D y i h + 2 * F.bound * s * Tree.mass D y i h := by
  let := q.finite
  have b := q.age_int.const_mul (F.scale * δ)
  have m := integrable_const (μ:=μ) (2 * F.bound * s)
  have n : Integrable (fun u => F.scale * δ * age u + 2 * F.bound * s) μ := b.add m
  have l : ∀ᵐ u ∂μ, ‖cost F s u - Tree.frozen F v u‖ ≤ F.scale * δ * age u + 2 * F.bound * s := by
    filter_upwards [q.paths,q.aligned v δ z] with u e j
    exact aligned_cost e j k d F
  have w := norm_integral_le_of_norm_le n l
  rw [integral_add b m,integral_const_mul,q.duration,integral_const,smul_eq_mul,q.mass,
    mul_comm (Tree.mass _ _ _ _),integral_sub (q.cost_int F s) (q.frozen_int F v)] at w
  exact w

theorem Basic.narrow (q : Basic D y i h μ)
    (z : Around i h v δ) (F : Probe) (d : 0 ≤ δ) (k : 0 < s) :
    ‖expect F s μ - target F D y i h‖ ≤
      2 * F.scale * δ * Windows.occupancy D y i h + 2 * F.bound * s * Tree.mass D y i h :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (q.near z F d k) (q.frozen_error z F)).trans_eq (by ring))

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
