/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutMeasured
public import PlasmaLean.Design.CircularMovingGraphCutGrid

/-! # Room for the fixed measurement grid and a compact kinetic support -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Burn.Operating Bath.Burn Bath.Burn.Retain
variable {A O W B E : Set Space} {c C M L : ℝ} {U : ℝ → Set Space}

open Metric

theorem grid_space (o : Regular O) (w : IsOpen W) (sub : closure O ⊆ W) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ E U, Observes A O W B c C L E U →
      thickening 3 E ⊆ Dilation.back L ⁻¹' W := by
  obtain ⟨δ,pd,d⟩ := o.bd.isCompact_closure.exists_cthickening_subset_open w sub
  rw [cthickening_closure] at d
  have lim : Tendsto (fun L => (3:ℝ)*L⁻¹ + C * increment L) atTop (𝓝 0) := by
    simpa only [increment,mul_zero,add_zero] using
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 3).add
        ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).const_mul C))
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds pd)] with L pl ht
  intro E U e
  have a := e.upper
  rw [thickness pl] at a
  intro x hx
  obtain ⟨y,hy,xy⟩ := mem_thickening_iff.mp hx
  obtain ⟨z,hz,yz⟩ := mem_thickening_iff.mp (a (subset_closure hy))
  apply d
  refine mem_cthickening_of_dist_le _ (Dilation.back L z) _ _ hz ?_
  rw [Dilation.back,Dilation.back,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr pl).le]
  refine ((inv_mul_le_iff₀ pl).mpr ?_)
  have t := mul_lt_mul_of_pos_left ht pl
  rw [mul_add,show L*(3*L⁻¹)=3 by field_simp] at t
  exact (dist_triangle x y z).trans ((add_lt_add xy yz).trans t).le

theorem grid_clearance (a : Regular A) (o : Regular O)
    (pa : 0 < volume.real A) (ma : volume.real A < volume.real O)
    (w : IsOpen W) (sub : closure O ⊆ W) (pc : 0 < c) (R : ℝ) (pr : 0 ≤ R) :
    ∀ᶠ L : ℝ in atTop, ∀ E U, Observes A O W B c C L E U →
      (∃ k, Grid E (Dilation.back L ⁻¹' W) k) ∧
      IsCompact (cthickening R (Dilation.back L ⁻¹' O)) ∧
      cthickening R (Dilation.back L ⁻¹' O) ⊆ E := by
  filter_upwards [eventually_ge_atTop 1,
    grid_space (A := A) (B := B) (c := c) o w sub C,
    resolved (W := W) (B := B) (C := C) a o pa ma pc (R+1)] with L h g z
  intro E U e
  exact ⟨grid e.cuts.reg_E.bd (g E U e),
    isCompact_of_isClosed_isBounded isClosed_cthickening ((o.scale h).bd.cthickening),
    (cthickening_subset_thickening' (by linarith : 0 < R+1) (by linarith : R < R+1) _).trans
      (z E U e).1⟩

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
