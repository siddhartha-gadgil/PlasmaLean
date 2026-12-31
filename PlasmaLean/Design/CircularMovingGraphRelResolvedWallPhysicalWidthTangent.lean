/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthMirror

public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernelExterior

/-! # Exterior control of the mollified fraction by the rolling radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

variable {O : Set Space} {R : ℝ} {z y : Space}

theorem fraction_slope (b : Bornology.IsBounded O) (p : 0 < r) (z y : Space) :
    ‖fraction r O z - fraction r O y‖ ≤ 20 / r * ‖z - y‖ := by
  have u : Mollifier.upper * Real.exp (-3.1) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right upper_le_exp (Real.exp_pos _).le).trans
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have j (w : Space) (_ : w ∈ (univ : Set Space)) : ‖fderiv ℝ (fraction r O) w‖ ≤ 20 / r := by
    have h := gradient_mass b p (by norm_num) (Mollifier.range p O w).2 u
    rw [_root_.gradient,LinearIsometryEquiv.norm_map] at h
    rw [le_div_iff₀' p]
    linarith
  exact (convex_univ : Convex ℝ (univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (smooth_fraction b p).differentiable (by simp) x) j (mem_univ y) (mem_univ z)

theorem outer_ball (g : Rolling O R) (h : z ∉ O) (q : infDist z O ≤ R) :
    ∃ y : Space, ball y R ⊆ Oᶜ ∧ ‖z - y‖ ≤ R := by
  rcases eq_or_lt_of_le (infDist_nonneg : 0 ≤ infDist z O) with d|d
  · obtain ⟨y,f,e⟩ := front g h
    have u : z = y := dist_eq_zero.mp (e.symm.trans d.symm)
    subst y
    obtain ⟨n,k,_,b⟩ := g.normal z f
    refine ⟨_,b,?_⟩
    rw [show z - (z + R • n) = -(R • n) by abel]
    simp [norm_smul,k,abs_of_pos g.positive]
  obtain ⟨y,n,k,e,c⟩ := Mollifier.exterior g d
  refine ⟨_,c,?_⟩
  rw [← dist_eq_norm,e,axial k,abs_of_nonpos (sub_nonpos.mpr q)]
  linarith

theorem exterior_fraction (g : Rolling O R) (p : 0 < r) (q : 200 * r ≤ R) (h : z ∉ O) :
    fraction r O z ≤ 0.6 := by
  by_cases k : r < infDist z O
  · have v : fraction r O z = 0 := fraction_outside p g.openSet.measurableSet fun y u j =>
      k.not_ge ((infDist_le_dist_of_mem j).trans ((dist_comm _ _).trans_le (mem_ball.mp u).le))
    rw [v]
    norm_num
  obtain ⟨y,c,d⟩ := outer_ball g h (by linarith)
  have b := g.positive
  let a := r / (200 * R)
  have i : 0 ≤ a := by unfold a; positivity
  have l : a * R = r / 200 := by unfold a; field_simp
  have t : 0 ≤ 1 - a := by
    apply nonneg_of_mul_nonneg_left _ b
    rw [sub_mul,one_mul,l]
    linarith
  let u := y + (1-a) • (z-y)
  have e : ‖u - y‖ ≤ R - r / 200 := by
    unfold u
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t]
    apply (mul_le_mul_of_nonneg_left d t).trans_eq
    rw [sub_mul,one_mul,l]
  have f : ‖z-u‖ ≤ r / 200 := by
    rw [show z-u = a • (z-y) by unfold u; module,norm_smul,Real.norm_eq_abs,abs_of_nonneg i]
    exact (mul_le_mul_of_nonneg_left d i).trans_eq l
  have m : ‖u-y‖ ^ 2 + r ^ 2 ≤ R ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) e 2,
      mul_le_mul_of_nonneg_right q p.le,sq_nonneg r]
  have j := exterior_half b p g.openSet.measurableSet m c
  have n := fraction_slope g.bounded p z u
  rw [Real.norm_eq_abs] at n
  have w := ((le_abs_self _).trans n).trans (mul_le_mul_of_nonneg_left f (by positivity))
  rw [show 20 / r * (r / 200) = 0.1 by field_simp; norm_num] at w
  linarith only [j,w]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
