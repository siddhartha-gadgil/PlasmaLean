/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelConeWave
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffObserve
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffScale

/-! # Uniform free electric field from the two corrected current sheets -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace Sheet
open Stress
open scoped Classical

open MaxwellGroup
open MaxwellGroup.Kirchhoff Bath.Burn.Rel.Flight.Species

open ConeGeometry
open scoped ENNReal

/-- Uniform electric estimate, independent of the smoothing radius and shape. -/
def ElectricBound (B : Space → Space) (S : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ U : MaxwellGroup.State,
    (∀ᵐ x, U x = magnetic ((B ∘ Dilation.back L) x)) →
    ∀ k : MaxwellGroup.Kernel, ∀ h : ℝ, k.UnitAt h → ∀ t ∈ Icc 0 S, ∀ y,
    ‖readE (k.observe (free t U) y)‖ ≤ C

theorem Carries.bound {F G : Plane → Space} {S : ℝ} {B : Space → Space}
    (r : Carries B F G) (p : 0 < S) (f : ContDiff ℝ 2 F) (g : ContDiff ℝ 2 G)
    (m : M7 F S) (n : M7 G S) : ElectricBound B S := by
  obtain ⟨J,N,cj,cn,h⟩ := r
  have a : Represents B F G J N := h
  obtain ⟨M,pm,j⟩ := cap cj
  obtain ⟨D,pd,b⟩ := cap cn
  obtain ⟨C,pc,i⟩ := cone_bound f m
  obtain ⟨E,pe,o⟩ := cone_bound g n
  refine ⟨D*E + M*C,by positivity,?_⟩
  filter_upwards [i,o,eventually_gt_atTop 0] with L hi ho pl U u k h hk t ht y
  have c : Continuous (fun t => ‖readE (k.observe (free t U) y)‖) :=
    (readE.continuous.comp (k.observe_joint.comp (continuous_const.prodMk (free_cont U)))).norm
  apply all_time c p _ ht
  let w (x : Space) := ENNReal.ofReal (k.f (x-y))
  have d : Measurable w := (k.smooth.continuous.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  filter_upwards [hi w d (unit_mass hk y),ho w d (unit_mass hk y),
    ae_restrict_mem measurableSet_Ioc] with s x z hs
  have v := (a.scale pl).observe_cost u (contDiff_const.smul f) (contDiff_const.smul g)
    j b hk y s hs.1.le
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ D*E+M*C)).mp
  rw [ofReal_norm_eq_eNorm,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul pd,ENNReal.ofReal_mul pm]
  refine v.trans ?_
  rw [mul_add,mul_left_comm (ENNReal.ofReal s) (ENNReal.ofReal D),
    mul_left_comm (ENNReal.ofReal s) (ENNReal.ofReal M)]
  exact add_le_add (mul_le_mul_right z _) (mul_le_mul_right x _)

/-- Electric part of the free Maxwell estimate in N471 for actual wall data. -/
theorem wall_electric {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ} (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    {S : ℝ} (p : 0 < S) : ElectricBound (v.field H - H) S := by
  obtain ⟨m,n⟩ := wall_m7 u S p.le
  refine (wall u).bound p ?_ ?_ m n
  · rw [← u.first]
    exact (u.reg.point_smooth i).of_le (by norm_num)
  rw [← u.last]
  exact (u.reg.point_smooth o).of_le (by norm_num)

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
