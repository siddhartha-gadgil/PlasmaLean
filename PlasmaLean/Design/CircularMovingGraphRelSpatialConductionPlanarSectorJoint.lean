/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorSlicing

/-! # Absolute integrability of the current jointly in time and angle -/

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
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}


open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal
open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary
variable {ρ : ℝ} {A B J : Space → Space}

namespace Meridian
open Cuts

variable (m : BodyMask w)
    (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle w.W C Λ tol)

theorem radial_bound {f : Space → ℝ} (h : Integrable f) :
    ∀ᵐ θ ∂volume.restrict angles, ‖radialSlice f θ‖ ≤ radialSlice (fun z => ‖f z‖) θ := by
  have i := (cart_preserving.integrable_comp_of_integrable h.norm).integral_prod_left
  filter_upwards [(polar_integrable i).prod_left_ae] with θ u
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _)) u ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change ‖r * ∫ z, f (point θ r z)‖ ≤ r * ∫ z, ‖f (point θ r z)‖
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (le_of_lt hr)

theorem section_bound (h : Integrable (weighted J)) :
    (∫ θ in angles, ‖sectionCurrent J θ‖) ≤ (2*π) * ∫ x, ‖weighted J x‖ := by
  obtain ⟨i,e⟩ := cylindrical h.norm
  rw [e,←inv_mul_le_iff₀ two_pi_pos,←integral_const_mul]
  refine integral_mono_ae ((exact_mean h).1.norm.const_mul _) i ?_
  filter_upwards [radial_bound h] with θ hθ
  rw [slice_exact,norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr two_pi_pos)] at hθ
  exact hθ

theorem section_meas (pe : 0 < ε) : StronglyMeasurable
    (Function.uncurry (fun t => sectionCurrent (densitySI r t))) := by
  have i : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      (p.1.1.1, point p.1.1.2 p.1.2 p.2)) := by
    unfold point
    exact (by fun_prop : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.1.1)).prodMk
      (cart.measurable.comp (by simp_rw [polarCoord_symm_apply]; fun_prop))
  have a := (densitySI_meas r pe).comp i
  have b : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      crossing (densitySI r p.1.1.1) p.1.1.2 p.1.2 p.2) := by
    unfold crossing
    apply Measurable.sub
    · exact (by fun_prop : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
        cos p.1.1.2)).mul ((by fun_prop : Continuous (fun z : Space => z 1)).measurable.comp a)
    · exact (by fun_prop : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
        sin p.1.1.2)).mul ((by fun_prop : Continuous (fun z : Space => z 0)).measurable.comp a)
  exact (b.stronglyMeasurable.integral_prod_right' (ν:=volume)).integral_prod_right'
    (ν:=volume.restrict (Ioi 0))

theorem section_int (pe : 0 < ε) (pl : 0 < Λ)
    (k : EqOn (Conduction.scale Λ m.meanField) (Conduction.scale Λ angularUnit) (carrier w.v Λ))
    {h : ℝ} (hh : h ≤ 10) :
    Integrable (Function.uncurry (fun t => sectionCurrent (densitySI r t)))
      ((volume.restrict (Ioc 0 h)).prod (volume.restrict angles)) := by
  have a := section_meas r pe
  refine (integrable_prod_iff a.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (mean_SI m r pe pl k ⟨ht.1.le,ht.2.trans hh⟩).1
  refine (integrable_const ((2*π) * ∫ z, envelope m ε N L Λ par z)).mono'
    (a.norm.integral_prod_right' (ν:=volume.restrict angles)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨i,b⟩ := pointwise_bound m r pe pl k ⟨ht.1.le,ht.2.trans hh⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact (section_bound i).trans (mul_le_mul_of_nonneg_left
    (integral_mono_ae i.norm (envelope_int m pl) b) two_pi_pos.le)

end Meridian

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
