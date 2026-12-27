/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelConeWave
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffProbe
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffScale

/-! # Integrating the incident cone against a moving pressure sheet -/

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

variable {F G J N : Plane → Space} {B : Space → Space} {M D S : ℝ}
    {k : MaxwellGroup.Kernel} {h : ℝ}

theorem unit_mass (hk : k.UnitAt h) (y : Space) :
    (∫⁻ x, ENNReal.ofReal (k.f (x-y))) = 1 := by
  rw [(measurePreserving_sub_right volume y).lintegral_comp
    k.smooth.continuous.measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal
      (k.smooth.continuous.integrable_of_hasCompactSupport k.compact)
      (ae_of_all _ hk.pos), hk.mass,ENNReal.ofReal_one]

theorem read_probe (k : MaxwellGroup.Kernel) (U : MaxwellGroup.State) (y e : Space) :
    ⟪readE (k.observe U y),e⟫ = ∫ x, ⟪readE (U x),k.f (x-y) • e⟫ := by
  rw [MaxwellGroup.Kernel.observe,← readE.integral_comp_comm (k.observe_int U y),
    real_inner_comm,← integral_inner (readE.integrable_comp (k.observe_int U y))]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_comm,map_smul,real_inner_smul_left,real_inner_smul_right,← k.even (x-y),neg_sub]

theorem Represents.observe_cost {U : MaxwellGroup.State} (r : Represents B F G J N)
    (u : ∀ᵐ x, U x = magnetic (B x)) (f : ContDiff ℝ 2 F) (g : ContDiff ℝ 2 G)
    (j : ∀ᵐ q ∂cellMeasure, ‖J q‖ ≤ M) (n : ∀ᵐ q ∂cellMeasure, ‖N q‖ ≤ D)
    (hk : k.UnitAt h) (y : Space) (t : ℝ) (pt : 0 ≤ t) :
    let a := fun x => ENNReal.ofReal (k.f (x-y))
    ‖readE (k.observe (free t U) y)‖ₑ ≤ ENNReal.ofReal t *
      (ENNReal.ofReal D * traceCost G a t + ENNReal.ofReal M * traceCost F a t) := by
  let v := readE (k.observe (free t U) y)
  by_cases hv : v = 0
  · dsimp only
    rw [show readE (k.observe (free t U) y) = 0 from hv,eNorm_zero]
    exact zero_le
  let e := ‖v‖⁻¹ • v
  have ne : ‖e‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hv
  have eq : ⟪v,e⟫ = ‖v‖ := by
    rw [show e = _ from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq,
      sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hv)]
  have c : ContDiff ℝ 1 (fun x => k.f (x-y) • e) :=
    ((k.smooth.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).smul contDiff_const
  have a : HasCompactSupport (fun x => k.f (x-y) • e) :=
    (k.compact.comp_homeomorph (Homeomorph.subRight y)).smul_right
  change ‖v‖ₑ ≤ _
  rw [← eNorm_norm,← eq]
  unfold v
  rw [read_probe]
  exact r.cost u c a f g j n (by have := k.smooth.continuous; fun_prop)
    (fun x => by rw [← ofReal_norm_eq_eNorm,norm_smul,ne,mul_one,Real.norm_of_nonneg (hk.pos _)]) t pt

theorem all_time {φ : ℝ → ℝ} (c : Continuous φ) (p : 0 < S) (h : ∀ᵐ t ∂volume.restrict (Ioc 0 S),
    φ t ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) : φ t ≤ M := by
  have j : (fun x => min (φ x) M) =ᵐ[volume.restrict (Icc 0 S)] φ := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    filter_upwards [h] with y b using min_eq_left b
  apply le_of_eq_of_le (Measure.eqOn_of_ae_eq j (c.min continuous_const).continuousOn
    c.continuousOn (by rw [interior_Icc,closure_Ioo p.ne] ) ht).symm
  exact min_le_right _ _

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
