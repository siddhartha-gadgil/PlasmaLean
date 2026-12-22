/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFluxShellEndpoints

/-! # Uniform smallness of test energy near an interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

theorem CurvedFace.small_test (i : CurvedFace) {Ω : Set Space} {F : Space → Space}
    (op : IsOpen Ω) (sub : range i.toTestFace.map ⊆ Ω) (c : ContinuousOn F Ω)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ V : Set Space, IsOpen V ∧ range i.toTestFace.map ⊆ V ∧ V ⊆ Ω ∧
      ∀ D ⊆ V, IsCompact D → (∫ x in D, ‖F x‖^2) < ε := by
  have cp : IsCompact (range i.toTestFace.map) := i.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨δ,pδ,inc⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨M,bd⟩ := (cp.cthickening (r := δ)).exists_bound_of_continuousOn
    ((c.mono inc).norm.pow 2)
  let B := |M| + 1
  have pb : 0 < B := by unfold B; positivity
  have pos := div_pos pe pb
  obtain ⟨O,so,oo,small⟩ := (range i.toTestFace.map).exists_isOpen_lt_of_lt
    (μ := volume) (ENNReal.ofReal (ε/B)) (by rw [i.torus_null]; exact ENNReal.ofReal_pos.mpr pos)
  have inside := thickening_subset_cthickening δ (range i.toTestFace.map)
  refine ⟨O ∩ thickening δ (range i.toTestFace.map),oo.inter isOpen_thickening,
    subset_inter so (self_subset_thickening pδ _),inter_subset_right.trans (inside.trans inc),?_⟩
  intro D sd kd
  have dk := (sd.trans inter_subset_right).trans inside
  have sm := (measure_mono (sd.trans inter_subset_left)).trans_lt small
  have lt := (ENNReal.toReal_lt_toReal kd.measure_lt_top.ne ENNReal.ofReal_ne_top).mpr sm
  rw [ENNReal.toReal_ofReal pos.le,lt_div_iff₀ pb] at lt
  refine lt_of_le_of_lt ?_ lt
  rw [← Measure.real,← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae (((c.mono (dk.trans inc)).norm.pow 2).integrableOn_compact kd)
    (continuousOn_const.integrableOn_compact kd)
  filter_upwards [ae_restrict_mem kd.measurableSet] with x hx
  exact (le_abs_self _).trans ((bd x (dk hx)).trans
    ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))

end Persist

end PlasmaLean.Circular.Construction.Flow
