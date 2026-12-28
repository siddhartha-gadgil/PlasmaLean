/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWeakDevice

/-! # Smooth angular profiles on arbitrarily narrow meridians -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial

open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal

variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}

open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary

/-- A smooth angular density relative to a chosen half-plane. The width
parameter is measured by the deficit in the direction cosine. -/
structure SectorProfile (ρ : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ 3 f
  nonneg : ∀ x, 0 ≤ f x
  positive : 0 < f 1
  off : ∀ x ≤ 1-ρ/2, f x = 0
  normalized : (∫ φ in (0:ℝ)..2*π, f (cos φ)) = 1

variable {ρ : ℝ}

theorem sector_profile (p : 0 < ρ) : Nonempty (SectorProfile ρ) := by
  let b : ContDiffBump (1:ℝ) := ⟨ρ/4,ρ/2,by positivity,by linarith⟩
  let N := ∫ φ in (0:ℝ)..2*π, b (cos φ)
  have h : b 1 = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  have pos : 0 < N := by
    have c : Continuous (fun φ => b (cos φ)) := b.continuous.comp continuous_cos
    have d := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => (0:ℝ)) (g := fun φ => b (cos φ)) two_pi_pos
      continuousOn_const c.continuousOn (fun _ _ => b.nonneg)
      ⟨0,⟨le_rfl,two_pi_pos.le⟩,by rw [cos_zero,h]; exact one_pos⟩
    simpa [N] using d
  refine ⟨fun x => b x/N,(show ContDiff ℝ 3 (b : ℝ → ℝ) by
    simpa using b.contDiff (n:=3)).div_const _,fun _ => div_nonneg b.nonneg pos.le,
    by rw [h]; positivity,fun x hx => ?_,?_⟩
  · have z : b x = 0 := by
      by_contra q
      have a : x ∈ Function.support (b : ℝ → ℝ) := q
      rw [b.support_eq,mem_ball,Real.dist_eq] at a
      have e : |x-1| < ρ/2 := a
      linarith [(abs_lt.mp e).1]
    rw [z,zero_div]
  rw [intervalIntegral.integral_div]
  exact div_self pos.ne'

def alignment (θ : ℝ) (x : Space) :=
  (x 0 * cos θ + x 1 * sin θ) * (√(r2 x))⁻¹

namespace SectorProfile

variable (b : SectorProfile ρ)

def weight (θ : ℝ) (x : Space) := b.f (alignment θ x)

def angular (θ φ : ℝ) := b.f (cos (φ-θ))

theorem angular_cont (θ : ℝ) : Continuous (b.angular θ) :=
  b.smooth.continuous.comp (show Continuous (fun φ => cos (φ-θ)) by fun_prop)

theorem angular_mass (θ : ℝ) : ∫ φ, b.angular θ φ ∂angles = 1 := by
  rw [angles,← intervalIntegral.integral_of_le two_pi_pos.le]
  have eq := (Real.cos_periodic.comp b.f).intervalIntegral_add_eq (-θ) 0
  rw [zero_add,add_comm (-θ)] at eq
  unfold angular
  rw [intervalIntegral.integral_comp_sub_right (fun φ => b.f (cos φ)),zero_sub,
    sub_eq_add_neg]
  exact eq.trans b.normalized

theorem angular_integrable (θ : ℝ) : Integrable (b.angular θ) angles :=
  ((b.angular_cont θ).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self


private theorem alignment_torus {A B : ℝ → ℝ → ℝ} (θ : ℝ) (q : Plane) :
    alignment θ (torusMap A B q) = A q.1 q.2 / |A q.1 q.2| * cos (q.2-θ) := by
  have e : r2 (torusMap A B q) = A q.1 q.2 ^ 2 := by
    change (A q.1 q.2 * cos q.2)^2 + (A q.1 q.2 * sin q.2)^2 = _
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  rw [alignment,e,sqrt_sq_eq_abs,cos_sub]
  change (A q.1 q.2 * cos q.2 * cos θ + A q.1 q.2 * sin q.2 * sin θ) * _ = _
  ring

/-- Sign changes of the cylindrical radius are impossible by
embeddedness and connectedness. Negative radius shifts longitude by π.
Thus the profile on each torus is normalized independently. -/
theorem angular_trace (a : PhysicalFace Ψ j) (θ : ℝ) :
    ∃ α, ∀ q : Plane, b.weight θ (movedPoint Ψ j q) = b.angular α q.2 := by
  obtain ⟨A,B,e,m⟩ := a.shape
  let R (q : Plane) := A q.1 q.2
  have c : Continuous R := e.contDiff_R.continuous
  have nz (q : Plane) : R q ≠ 0 := surface_axial e q
  have no : 0 ∉ range R := by rintro ⟨q,h⟩; exact nz q h
  rcases (nz 0).lt_or_gt with p|p
  · refine ⟨θ+π,fun q => ?_⟩
    have n : R q < 0 := lt_of_not_ge fun h => no (intermediate_value_univ 0 q c ⟨p.le,h⟩)
    rw [weight,m,alignment_torus,angular,← sub_sub,cos_sub_pi,abs_of_neg n,div_neg,
      div_self (nz q),neg_mul,one_mul]
  refine ⟨θ,fun q => ?_⟩
  have n : 0 < R q := lt_of_not_ge fun h => no (intermediate_value_univ q 0 c ⟨h,p.le⟩)
  rw [weight,m,alignment_torus,angular,abs_of_pos n,div_self (nz q),one_mul]

end SectorProfile

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
