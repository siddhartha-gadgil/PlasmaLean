/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitLabWeight

/-! # Actual momentum integrals in a translated frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Sample

variable {φ : Weight} {S A : ℝ}

/-- Extension by zero in time converts the observed interval to the
common part of the pulse and the limiting slab. No endpoint value of the
test enters. -/
theorem interval_cut (a : 0 ≤ A) (p : 0 ≤ S) {d e : ℝ → ℝ}
    (i : ∀ t ∈ Ioo 0 S, d t = e t) (z : ∀ t, S ≤ t → d t = 0) :
    (∫ t in (0:ℝ)..A, d t) = ∫ t in (0:ℝ)..min A S, e t := by
  have r : Ioc 0 A ∩ Iic S = Ioc 0 (min A S) := Ioc_inter_Iic _ _ _
  rw [intervalIntegral.integral_of_le a,intervalIntegral.integral_of_le (le_min a p),
    ← r,← setIntegral_indicator measurableSet_Iic]
  apply integral_congr_ae
  have v : ∀ᵐ t ∂volume, t ≠ S := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae v] with t l n
  by_cases q : t ∈ Iic S
  · rw [indicator_of_mem q]
    exact i t ⟨l.1,lt_of_le_of_ne q n⟩
  rw [indicator_of_notMem q,z t (le_of_not_ge q)]

/-- For a compact kinetic test the spatial patch is invisible in the
integral. The only effect of the cutoff is the upper time endpoint. -/
theorem remove_patch (a : 0 ≤ A) (p : 0 ≤ S) (φ : Weight)
    (V : ℝ → Space → Species.Momentum → ℝ) :
    (∫ t in (0:ℝ)..A, ∫ x, Rel.Kernel.Local.Reaction.patch (region S φ)
      (fun v w => ∫ y, V v w y * cellTest φ (WithLp.toLp 2 (v,w)) y ∂Species.μ) t x) =
      ∫ t in (0:ℝ)..min A S, ∫ x, ∫ y, V t x y * cellTest φ (WithLp.toLp 2 (t,x)) y
        ∂Species.μ := by
  apply interval_cut a p
  · intro t i
    apply integral_congr_ae
    filter_upwards with x
    unfold Rel.Kernel.Local.Reaction.patch
    by_cases l : WithLp.toLp 2 (t,x) ∈ region S φ
    · rw [indicator_of_mem l]
    rw [indicator_of_notMem l]
    simp [region_off i l]
  intro t b
  apply integral_eq_zero_of_ae
  filter_upwards with x
  have l : WithLp.toLp 2 (t,x) ∉ region S φ := fun h => (not_lt.mpr b) h.1.2
  rw [Rel.Kernel.Local.Reaction.patch,indicator_of_notMem l]
  rfl

/-- Move a translated test through the physical phase-space integral.
This uses absolute integrability in all variables in the phase fiber. -/
theorem offset_moment (h : Test φ) (a : Space) (t : ℝ) (u : Total) :
    moment (offsetTest a φ) t u =
      ∫ x, ∫ y, u (x+a,y) * cellTest φ (WithLp.toLp 2 (t,x)) y ∂Species.μ := by
  have k := offset_test a h
  obtain ⟨C,b⟩ := k.bound
  have i : Integrable (fun v => u v * eval (offsetTest a φ) t v) Species.ν := by
    refine (L1.integrable_coeFn u).mul_bdd (k.eval_cont t).aestronglyMeasurable
      (ae_of_all _ fun v => ?_) (c := C)
    simpa only [Complex.norm_real] using b t v
  rw [moment,integral_prod _ i,← integral_add_right_eq_self
    (fun x => ∫ y, u (x,y) * eval (offsetTest a φ) t (x,y) ∂Species.μ) a]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  simp only [eval,offsetTest,add_sub_cancel_right]
  rfl

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
