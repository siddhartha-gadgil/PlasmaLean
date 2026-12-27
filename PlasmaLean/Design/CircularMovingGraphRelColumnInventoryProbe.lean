/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventoryRate

/-! # Identification of the initial state and derivative by moment probes -/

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

variable {a : Preparation} {c N t : ℝ} {z : Zone a c N}

open Kernel.Local.Reaction Pulse.Exterior

namespace Inventory

variable (p : Inventory z)

theorem initial (e : ℝ) (h : 0 ≤ N) :
    p.cell 0 = seedCell (initialSeed z e N h) := by
  apply Lp.ext
  refine EventuallyEq.trans ?_ (seedCell_ae _).symm
  apply all_species_ae
  intro i
  have j := Measure.ae_count_iff.mp (L1.integrable_coeFn (p.cell 0)).prod_right_ae i
  have k : Continuous (fun x => distribution z N (i,x)) :=
    (dist_cont z N).comp (continuous_const.prodMk continuous_id)
  apply ae_eq_of_integral_contDiff_smul_eq j.locallyIntegrable k.locallyIntegrable
  intro g c _
  simp only [smul_eq_mul,mul_comm (g _)]
  rw [p.test (by simp : (0:ℝ) ∈ Icc 0 10) i g c.continuous.measurable,species_zero,
    dist_eval z N i g c.continuous.measurable]

theorem dt_eq (i : Fin 6) (s : ℝ) (x : Space) :
    dt p.profile s (i,x) = N * (p i).partialTime s x := by
  have j : HasDerivAt (fun t : ℝ => (t,x)) (1,0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)
  exact (((p.smooth i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s j).unique
    (((p i).partialTime_spec x s).const_mul N)

theorem weak_slope (h : t ∈ Ioo 0 10) (i : Fin 6)
    {g : Space → ℝ} (c : Continuous g) (k : HasCompactSupport g) :
    (∫ x, dt p.profile t (i,x) * g x) = N * speciesSource z i g t := by
  simp_rw [p.dt_eq,mul_assoc,integral_const_mul,(p i).slope_test (species_equation z i) h c k]

/-- Agreement on all compact probes suffices to identify the time derivative
against any locally integrable source. -/
theorem derivative (h : t ∈ Ioo 0 10) {F : Species.Momentum → ℝ}
    (j : Integrable F Species.μ)
    (q : ∀ i, ∀ g : Space → ℝ, Continuous g → HasCompactSupport g →
      (∫ x, F (i,x) * g x) = N * speciesSource z i g t) :
    ∀ᵐ y ∂Species.μ, dt p.profile t y = F y := by
  apply all_species_ae
  intro i
  have c : Continuous (fun x => dt p.profile t (i,x)) := by
    simp_rw [p.dt_eq]
    exact continuous_const.mul ((p i).slope_cont _)
  apply ae_eq_of_integral_contDiff_smul_eq c.locallyIntegrable
    (Measure.ae_count_iff.mp j.prod_right_ae i).locallyIntegrable
  intro g s k
  simp only [smul_eq_mul,mul_comm (g _)]
  rw [p.weak_slope h i s.continuous k,q i g s.continuous k]

end Inventory

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
