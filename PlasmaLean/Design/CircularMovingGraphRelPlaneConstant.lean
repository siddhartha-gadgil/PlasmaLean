/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlanePrimitive

/-! # Uniqueness up to a constant on the interval of offsets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

namespace Offset

variable {g f : ℝ → ℝ} {a b w : ℝ}


/-- A distribution with vanishing derivative on the larger strip is
a.e. constant on the smaller strip. -/
theorem constant (p : 0 < w) (l : LocallyIntegrable f volume)
    (z : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Icc (-w) w → (∫ x, deriv g x * f x) = 0) :
    ∃ C : ℝ, ∀ᵐ s ∂volume.restrict (Ioo (-w) w), f s = C := by
  let b : ContDiffBump (0:ℝ) := ⟨w/2,w,half_pos p,half_lt_self p⟩
  let B := b.normed (volume : Measure ℝ)
  have d : ContDiff ℝ ∞ B := b.contDiff_normed
  have bp : ∀ x ∉ Icc (-w) w, B x = 0 := by
    intro x e
    by_contra h
    have a : x ∈ Function.support (b.normed volume) := h
    rw [b.support_normed_eq,mem_ball,Real.dist_eq,sub_zero] at a
    exact e (abs_le.mp a.le)
  have bc := HasCompactSupport.intro isCompact_Icc bp
  have L : Integrable B := d.continuous.integrable_of_hasCompactSupport bc
  let C := ∫ x, B x * f x
  refine ⟨C,?_⟩
  have c : LocallyIntegrable (fun x => f x - C) volume :=
    l.sub (continuous_const.locallyIntegrable)
  have r : ∀ᵐ x, x ∈ Ioo (-w) w → f x - C = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (c.locallyIntegrableOn _) ?_
    intro g cg k u
    let a := ∫ x, g x
    let h := fun x => g x - a * B x
    have i : Integrable g := cg.continuous.integrable_of_hasCompactSupport k
    have sm : ContDiff ℝ ∞ h := cg.sub (contDiff_const.mul d)
    have supp (x : ℝ) (v : x ∉ Icc (-w) w) : h x = 0 := by
      have t : g x = 0 := by
        by_contra j
        exact v (Ioo_subset_Icc_self (u (subset_tsupport _ j)))
      unfold h
      rw [t,bp x v,mul_zero,sub_zero]
    have zero : (∫ x, h x) = 0 := by
      unfold h
      rw [integral_sub i (L.const_mul _),integral_const_mul,
        show (∫ x, B x) = 1 from b.integral_normed,mul_one,sub_self]
    obtain ⟨φ,e,b,m,q⟩ := primitive sm (HasCompactSupport.intro isCompact_Icc supp) supp zero
    have s := z φ e b m
    have a₁ : Integrable (fun x => g x * f x) :=
      l.integrable_smul_left_of_hasCompactSupport cg.continuous k
    have a₂ : Integrable (fun x => B x * f x) :=
      l.integrable_smul_left_of_hasCompactSupport d.continuous bc
    rw [q] at s
    simp only [h,sub_mul,mul_assoc] at s
    rw [integral_sub a₁ (a₂.const_mul _),integral_const_mul] at s
    simp only [smul_eq_mul,mul_sub]
    rw [integral_sub a₁ (i.mul_const _),integral_mul_const]
    exact s
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (r.mono fun _ e h => sub_eq_zero.mp (e h))

end Offset

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
