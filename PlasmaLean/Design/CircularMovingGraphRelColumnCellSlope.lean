/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventory

/-! # Tested time derivatives of the radial packets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

def speciesSource : Fin 6 → (Space → ℝ) → ℝ → ℝ :=
  ![z.deuteronSource,z.tritonSource,z.electronSource,z.slowSource,z.fastSource,z.neutralSource]

theorem species_equation (i : Fin 6) :
    SpeciesEquation (speciesLaw z i) (masses i) (speciesSource z i) := by
  fin_cases i
  · exact z.deuteron_equation
  · exact z.triton_equation
  · exact z.electron_equation
  · exact z.slow_equation
  · exact z.fast_equation
  · exact z.neutron_equation

namespace PacketPath

variable {ρ : ℝ → Measure Space} {m : ℝ} {Q : (Space → ℝ) → ℝ → ℝ}
    (p : PacketPath 10 ρ)

def partialTime (t : ℝ) (x : Space) :=
  fderiv ℝ (Function.uncurry p.f) (t,x) (1,0)

theorem slope_cont (t : ℝ) : Continuous (p.partialTime t) :=
  ((p.smooth.continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const

theorem partialTime_spec (x : Space) (t : ℝ) :
    HasDerivAt (fun s => p.f s x) (p.partialTime t x) t := by
  have i : HasDerivAt (fun s : ℝ => (s,x)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  exact (p.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t i

theorem slope_test (e : SpeciesEquation ρ m Q) (h : t ∈ Ioo 0 10)
    {g : Space → ℝ} (c : Continuous g) (k : HasCompactSupport g) :
    (∫ x, p.partialTime t x * g x) = Q g t := by
  have i : Integrable g := c.integrable_of_hasCompactSupport k
  obtain ⟨M,b⟩ := (p.compact.fderiv ℝ).exists_bound_of_continuous
    (p.smooth.continuous_fderiv (by simp))
  have j := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => p.f s x * g x) (F' := fun s x => p.partialTime s x * g x)
    (x₀ := t) univ_mem (Eventually.of_forall fun s =>
      ((p.smooth_at s).continuous.mul c).aestronglyMeasurable)
    (((p.smooth_at t).continuous.mul c).integrable_of_hasCompactSupport k.mul_left)
    ((p.slope_cont t).mul c).aestronglyMeasurable (by
      filter_upwards with x s _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm ..).trans
        (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _))) (norm_nonneg _))
    (i.norm.const_mul (M*‖((1,0) : ℝ × Space)‖))
    (Eventually.of_forall fun x s _ => (p.partialTime_spec x s).mul_const (g x))
  apply j.2.unique
  apply ((e.evolution g c).derivative h).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds h.1 h.2] with s hs
  exact p.eval s hs g c.measurable

end PacketPath

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
