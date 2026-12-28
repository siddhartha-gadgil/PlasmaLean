/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import PlasmaLean.Design.CircularMovingGraphRelEveryEnergyWindow

/-! # Regularity of energy on actual trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open GraphMetric.Cuts Sample
namespace Every

variable {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {L R M e t : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    {u : ℝ → Space → Cell}

variable (p : Traces b P masses (charges e) rate 10 L R M g x₀ U H J u)


open GraphMetric RelBackground

/-- The true stored energies are absolutely continuous. Their time derivatives
are the negatives of the loss evaluated on the actual kinetic cells almost
everywhere, including the nonlinear controller and radiation response. -/
theorem EnergyBalance.regularity (q : EnergyBalance b P u x₀ U H J) :
    ∃ h : MemLp H 2 volume, ∀ A : MaxwellGroup.State, A = 0 ∨ A = coilState h →
      AbsolutelyContinuousOnInterval (stored U A J u) 0 10 ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 10),
        HasDerivAt (stored U A J u) (-removed b P u t) t := by
  obtain ⟨h,c⟩ := q.window
  refine ⟨h,?_⟩
  intro A hA
  have w := (c A hA).1 0 (left_mem_Icc.mpr (by norm_num))
  let C := stored U A J u 0
  let D := fun t => ∫ r in (0:ℝ)..t, removed b P u r
  have g : Icc (0:ℝ) 10 = uIcc 0 10 := (uIcc_of_le (by norm_num)).symm
  have e : EqOn (stored U A J u) (fun t => C - D t) (Icc 0 10) := by
    intro t ht
    exact eq_sub_of_add_eq (w t ht)
  constructor
  · have k : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) 0 10 :=
      ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
    have d := q.loss_integrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    apply (k.sub d).congr
    rw [← g]
    exact e.symm
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae q.loss_integrable.ae_hasDerivAt_integral] with t ht j
  have i : t ∈ Icc (0:ℝ) 10 := Ioo_subset_Icc_self ht
  apply ((j (g ▸ i) 0 left_mem_uIcc).const_sub C).congr_of_eventuallyEq
  exact e.eventuallyEq.filter_mono (le_principal_iff.mpr (Icc_mem_nhds ht.1 ht.2))


end Every
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
