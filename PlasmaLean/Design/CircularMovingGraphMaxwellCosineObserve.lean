/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineRay

/-! # Uniform magnetic estimate against a probability probe -/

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

open scoped ENNReal

variable {B A : Space → Space} {F G : Map3} {J N : Ray → Map3}
    {M P Q S t h : ℝ} {a : Space → ℝ≥0∞}
    {k : MaxwellGroup.Kernel}

theorem Gradients.cost {U : MaxwellGroup.State} (r : Gradients B F G J N)
    (z : WeakSolenoidal univ B) (u : ∀ᵐ x, U x = magnetic (B x)) (b : RegularBound B M)
    (c : ContDiff ℝ ∞ A) (ka : HasCompactSupport A)
    (f : ContDiff ℝ 2 F) (g : ContDiff ℝ 2 G)
    (j : ∀ θ : Ray, ∀ᵐ q ∂cellMeasure, ‖J θ q‖ ≤ P)
    (n : ∀ θ : Ray, ∀ᵐ q ∂cellMeasure, ‖N θ q‖ ≤ Q)
    (m : Measurable a) (d : ∀ x, ‖A x‖ₑ ≤ a x) (w : (∫⁻ x, a x) = 1)
    (ht : t ∈ Icc 0 S) :
    ‖∫ x, ⟪readB (free t U x),A x⟫‖ₑ ≤ ENNReal.ofReal (1/(4*π)) *
      (ENNReal.ofReal (M + S*M) * sphereLaw univ +
        ENNReal.ofReal t * (ENNReal.ofReal Q * traceCost G a t +
          ENNReal.ofReal P * traceCost F a t)) := by
  rw [magnetic_test (magnetic_divergence z u) u c ka,eNorm_mul,
    Real.eNorm_of_nonneg (by positivity)]
  apply mul_le_mul_right
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have p := (probe_meas g m).comp (show Measurable (fun θ : Ray => t • (θ:Space)) by fun_prop)
  change _ ≤ ENNReal.ofReal (M + S*M) * sphereLaw univ +
      ENNReal.ofReal t * (ENNReal.ofReal Q * (∫⁻ θ : Ray, probe G a (t • (θ:Space)) ∂sphereLaw) +
        ENNReal.ofReal P * (∫⁻ θ : Ray, probe F a (t • (θ:Space)) ∂sphereLaw))
  rw [← lintegral_const_mul' (ENNReal.ofReal Q) _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal P) _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (show Measurable
      (fun θ : Ray => ENNReal.ofReal Q * probe G a (t • (θ:Space))) from measurable_const.mul p),
    ← lintegral_const_mul' (ENNReal.ofReal t) _ ENNReal.ofReal_ne_top,
    ← lintegral_const,← lintegral_add_left measurable_const]
  apply lintegral_mono
  intro θ
  exact r.ray_bound u b (c.of_le (by simp)) ka f g j n m d w ht θ _

theorem read_magnetic_probe (k : MaxwellGroup.Kernel) (U : MaxwellGroup.State) (y e : Space) :
    ⟪readB (k.observe U y),e⟫ = ∫ x, ⟪readB (U x),k.f (x-y) • e⟫ := by
  rw [MaxwellGroup.Kernel.observe,← readB.integral_comp_comm (k.observe_int U y),
    real_inner_comm,← integral_inner (readB.integrable_comp (k.observe_int U y))]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_comm,map_smul,real_inner_smul_left,real_inner_smul_right,← k.even (x-y),neg_sub]

theorem Gradients.observe_cost {U : MaxwellGroup.State} (r : Gradients B F G J N)
    (z : WeakSolenoidal univ B) (u : ∀ᵐ x, U x = magnetic (B x)) (b : RegularBound B M)
    (f : ContDiff ℝ 2 F) (g : ContDiff ℝ 2 G)
    (j : ∀ θ : Ray, ∀ᵐ q ∂cellMeasure, ‖J θ q‖ ≤ P)
    (n : ∀ θ : Ray, ∀ᵐ q ∂cellMeasure, ‖N θ q‖ ≤ Q)
    (hk : k.UnitAt h) (y : Space) (ht : t ∈ Icc 0 S) :
    let a := fun x => ENNReal.ofReal (k.f (x-y))
    ‖readB (k.observe (free t U) y)‖ₑ ≤ ENNReal.ofReal (1/(4*π)) *
      (ENNReal.ofReal (M + S*M) * sphereLaw univ +
        ENNReal.ofReal t * (ENNReal.ofReal Q * traceCost G a t +
          ENNReal.ofReal P * traceCost F a t)) := by
  let v := readB (k.observe (free t U) y)
  by_cases hv : v = 0
  · dsimp only
    rw [show readB (k.observe (free t U) y) = 0 from hv,eNorm_zero]
    exact zero_le
  let e := ‖v‖⁻¹ • v
  have ne : ‖e‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hv
  have eq : ⟪v,e⟫ = ‖v‖ := by
    rw [show e = _ from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq,
      sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hv)]
  have c : ContDiff ℝ ∞ (fun x => k.f (x-y) • e) :=
    (k.smooth.comp (contDiff_id.sub contDiff_const)).smul contDiff_const
  have ka : HasCompactSupport (fun x => k.f (x-y) • e) :=
    (k.compact.comp_homeomorph (Homeomorph.subRight y)).smul_right
  change ‖v‖ₑ ≤ _
  rw [← eNorm_norm,← eq]
  unfold v
  rw [read_magnetic_probe]
  exact r.cost z u b c ka f g j n (by have := k.smooth.continuous; fun_prop)
    (fun x => by rw [← ofReal_norm_eq_eNorm,norm_smul,ne,mul_one,
      Real.norm_of_nonneg (hk.pos _)]) (unit_mass hk y) ht

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
