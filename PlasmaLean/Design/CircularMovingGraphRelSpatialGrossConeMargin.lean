/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeMollify

/-! # Distance remaining before an exit at light speed -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Cone
open scoped Interval

variable {D W : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g k : Space → ℝ} {f : ℝ × Space → ℝ}


def margin (D : Set Space) (b : ℝ) (z : ℝ × Space) :=
  infDist z.2 Dᶜ - SI.light*(b-z.1)

def safe (D : Set Space) (b t : ℝ) := {x : Space | 0 < margin D b (t,x)}

theorem continuous_margin (D : Set Space) (b : ℝ) : Continuous (margin D b) :=
  ((continuous_infDist_pt _).comp continuous_snd).sub
    (continuous_const.mul (continuous_const.sub continuous_fst))

theorem margin_bound (D : Set Space) (b : ℝ) (z y : ℝ × Space) :
    margin D b z - margin D b y ≤ dist z.2 y.2 + SI.light*(z.1-y.1) := by
  have l : |infDist z.2 Dᶜ - infDist y.2 Dᶜ| ≤ dist z.2 y.2 := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using
      (lipschitz_infDist_pt Dᶜ).dist_le_mul z.2 y.2
  unfold margin
  linarith only [(abs_le.mp l).2]

theorem margin_grows (D : Set Space) (b : ℝ) : Growing (margin D b) := by
  intro x y h
  linarith only [margin_bound D b x y,h]

theorem margin_close (D : Set Space) (b : ℝ) {δ : ℝ}
    (z y : ℝ × Space) (h : dist z y < δ/(1+SI.light)) :
    margin D b z - margin D b y < δ := by
  have e := (lt_div_iff₀ (by linarith [light_pos] : (0:ℝ) < 1+SI.light)).mp h
  have m : dist z.2 y.2 ≤ dist z y := le_max_right _ _
  have l : z.1-y.1 ≤ dist z y := by
    rw [Prod.dist_eq,Real.dist_eq]
    exact (le_abs_self _).trans (le_max_left _ _)
  linarith only [margin_bound D b z y,m,mul_le_mul_of_nonneg_left l light_pos.le,e]

theorem safe_open (D : Set Space) (b t : ℝ) : IsOpen (safe D b t) :=
  isOpen_lt continuous_const ((continuous_margin D b).comp (continuous_const.prodMk continuous_id))

theorem safe_sub (D : Set Space) (ht : t ≤ b) : safe D b t ⊆ D := by
  intro x h
  by_contra nx
  change 0 < infDist x Dᶜ - SI.light*(b-t) at h
  rw [infDist_zero_of_mem (show x ∈ Dᶜ from nx)] at h
  exact (sub_nonpos.mpr (mul_nonneg light_pos.le (sub_nonneg.mpr ht))).not_gt h

theorem safe_end (d : Regular D) (b : ℝ) : safe D b b = D := by
  apply Subset.antisymm (safe_sub _ le_rfl)
  have nh : Dᶜ.Nonempty := by
    by_contra! h
    have e : D = univ := by simpa using h
    exact NormedSpace.unbounded_univ ℝ Space (e ▸ d.bd)
  intro x hx
  have p := (d.op.isClosed_compl.notMem_iff_infDist_pos nh).mp (notMem_compl_iff.mpr hx)
  simpa [safe,margin]

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
