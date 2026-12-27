/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineObserve

/-! # Uniform free magnetic field from the two corrected pressure sheets -/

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
open MaxwellGroup.Kirchhoff

open ConeGeometry
open scoped ENNReal

/-- Independent of dilation above a threshold and of the smoothing scale and shape. -/
def MagneticBound (B : Space → Space) (S : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ U : MaxwellGroup.State,
    (∀ᵐ x, U x = magnetic ((B ∘ Dilation.back L) x)) →
    ∀ k : MaxwellGroup.Kernel, ∀ h : ℝ, k.UnitAt h → ∀ t ∈ Icc 0 S, ∀ y,
    ‖readB (k.observe (free t U) y)‖ ≤ C

theorem MagneticSheets.bound {F G : Plane → Space} {S : ℝ} {B : Space → Space}
    (r : MagneticSheets B F G) (p : 0 < S) (f : ContDiff ℝ 2 F) (g : ContDiff ℝ 2 G)
    (m : M7 F S) (n : M7 G S) : MagneticBound B S := by
  obtain ⟨z,⟨M,pm,b⟩,⟨J,N,a,P,Q,pp,pq,j,d⟩⟩ := r
  obtain ⟨C,pc,i⟩ := cone_bound f m
  obtain ⟨D,pd,o⟩ := cone_bound g n
  let T := 1/(4*π) * ((M + S*M) * sphereLaw.real univ + (Q*D + P*C))
  have pt : 0 ≤ T := by unfold T; positivity
  refine ⟨T,pt,?_⟩
  filter_upwards [i,o,eventually_ge_atTop 1] with L hi ho ll U u k h hk t ht y
  have pl : 0 < L := one_pos.trans_le ll
  have c : Continuous (fun t => ‖readB (k.observe (free t U) y)‖) :=
    (readB.continuous.comp (k.observe_joint.comp (continuous_const.prodMk (free_cont U)))).norm
  apply all_time c p _ ht
  let w (x : Space) := ENNReal.ofReal (k.f (x-y))
  have e : Measurable w :=
    (k.smooth.continuous.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  filter_upwards [hi w e (unit_mass hk y),ho w e (unit_mass hk y),
    ae_restrict_mem measurableSet_Ioc] with s x l hs
  have v := (a.scale pl).observe_cost (scaled_weak pl z) u (regular_scale b ll)
    (contDiff_const.smul f) (contDiff_const.smul g) j d hk y (show s ∈ Icc 0 S from ⟨hs.1.le,hs.2⟩)
  apply (ENNReal.ofReal_le_ofReal_iff pt).mp
  unfold T
  rw [ofReal_norm_eq_eNorm,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),ofReal_measureReal,
    ENNReal.ofReal_add (mul_nonneg pq pd) (mul_nonneg pp pc),ENNReal.ofReal_mul pq,
    ENNReal.ofReal_mul pp]
  refine v.trans (mul_le_mul_right (add_le_add le_rfl ?_) _)
  rw [mul_add,mul_left_comm (ENNReal.ofReal s) (ENNReal.ofReal Q),
    mul_left_comm (ENNReal.ofReal s) (ENNReal.ofReal P)]
  exact add_le_add (mul_le_mul_right l _) (mul_le_mul_right x _)

/-- Magnetic part of the free Maxwell estimate in N471 for actual wall data. -/
theorem wall_magnetic {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ} (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    {S : ℝ} (p : 0 < S) : MagneticBound (v.field H - H) S := by
  obtain ⟨m,n⟩ := wall_m7 u S p.le
  refine (wall_gradients u).bound p ?_ ?_ m n
  · rw [← u.first]
    exact (u.reg.point_smooth i).of_le (by norm_num)
  rw [← u.last]
  exact (u.reg.point_smooth o).of_le (by norm_num)

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
