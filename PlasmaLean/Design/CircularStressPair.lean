/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressDilation

/-! # Simultaneous choice of amplitude for two prescribed pressure differences -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Stress

open PhaseData

theorem paired_scale {T : Set ℝ} (mt : MeasurableSet T) (pos : T ⊆ Ioi 0)
    (dense : Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1))
    {μ p q s : ℝ} (pm : 0 < μ) (pq : q < p) (qs : s < q) (M : ℝ) :
    ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ t ∈ T, ∃ u ∈ T, L^2*t = μ*(p-q) ∧ L^2*u = μ*(q-s) := by
  let c := (q-s)/(p-q)
  have pc : 0 < c := div_pos (sub_pos.mpr qs) (sub_pos.mpr pq)
  have ms : MeasurableSet ((fun t => c*t) ⁻¹' T) :=
    (measurable_const.mul measurable_id) mt
  have d := density_inter mt ms dense (dilate mt dense pc)
  obtain ⟨L,pl,ml,t,⟨ht,hu⟩,eq⟩ :=
    choose_scale (inter_subset_left.trans pos) d pm pq M
  refine ⟨L,pl,ml,t,ht,c*t,hu,eq,?_⟩
  rw [mul_left_comm,eq]
  unfold c
  have nz := (sub_pos.mpr pq).ne'
  field_simp

end Stress

end PlasmaLean.Circular.Construction.Flow
