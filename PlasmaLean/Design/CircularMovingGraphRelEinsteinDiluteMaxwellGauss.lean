/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwellData

/-! # Covariance of the electric Gauss law on every time slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace DiluteMaxwell

open Bath.Burn.Rel.Einstein Grey

open Fields.QSRank Discrepancy.Rays.Maxwell
open scoped Interval

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {pr : Rel.Kernel.Preparation} {a c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone pr c 1} {y : Rel.Kernel.Zone pr c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open MeteredRun
open MaxwellGroup Discrepancy.Rays.Maxwell.Actual


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

theorem backward {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc 0 (a^2*10)) : t/a^2 ∈ Icc (0:ℝ) 10 :=
  ⟨by exact div_nonneg ht.1 (sq_nonneg _),
    (div_le_iff₀ (by positivity)).mpr (ht.2.trans_eq (mul_comm _ _))⟩

theorem dilation {b : ℝ} (hb : 0 < b) (f : Space → ℝ) :
    (∫ x, f x) = b^3 * ∫ x, f (b • x) := by
  rw [Measure.integral_comp_smul_of_nonneg volume f b (hR := hb.le),smul_eq_mul]
  rw [show Module.finrank ℝ Space = 3 by simp [Space],mul_inv_cancel_left₀ (by positivity)]

theorem local_pull {b : ℝ} (hb : 0 < b) (op : IsOpen W) {F : Space → Space}
    (f : LocallyIntegrableOn F W volume) :
    LocallyIntegrableOn (F ∘ Dilation.back b) (Dilation.back b ⁻¹' W) volume := by
  have c : Continuous (Dilation.back b) := by unfold Dilation.back; fun_prop
  rw [locallyIntegrableOn_iff (op.preimage c).isLocallyClosed]
  intro S sub k
  have l := k.image c
  have i := (integrable_indicator_iff l.measurableSet).mpr
    (f.integrableOn_compact_subset (image_subset_iff.mpr sub) l)
  have m : MeasurableSet (Dilation.back b ⁻¹' (Dilation.back b '' S)) :=
    c.measurable l.measurableSet
  refine IntegrableOn.mono_set ((integrable_indicator_iff m).mp ?_) (subset_preimage_image _ _)
  rw [show (Dilation.back b ⁻¹' (Dilation.back b '' S)).indicator
      (F ∘ Dilation.back b) = (fun x => (Dilation.back b '' S).indicator F (Dilation.back b x)) from
    funext (fun _ => indicator_comp_right _)]
  exact i.comp_smul (inv_ne_zero hb.ne')

theorem electrical (ha : 0 < a) (op : IsOpen W)
    (r : MeteredRun v H x y (Gyro.epsVac/a^2) P P₀ R N Q L s rate W C Λ tol) :
    Cuts.Gauss (vessel a Λ W) (a^2*10) Gyro.epsVac (charge a r) (electric a r) := by
  have u : IsOpen (Dilation.back (SI.light*Λ) ⁻¹' W) :=
    op.preimage (by unfold Dilation.back; fun_prop)
  have g := r.valid.gauss
  have k : 0 < a^2 := by positivity
  have c : Continuous (Dilation.back (a^2)) := by unfold Dilation.back; fun_prop
  refine ⟨Gyro.eps_pos,?_,?_,?_⟩
  · intro t ht
    obtain ⟨m,b,h⟩ := g.density _ (backward ha ht)
    refine ⟨measurable_const.mul (m.comp c.measurable),‖(a^2)⁻¹‖*b,?_⟩
    rw [vessel,ae_restrict_iff' (u.preimage c).measurableSet]
    have p := Measure.quasiMeasurePreserving_smul (volume : Measure Space)
      (inv_ne_zero k.ne')
    filter_upwards [p.ae ((ae_restrict_iff' u.measurableSet).mp h)] with z hz sub
    rw [charge,norm_mul]
    exact mul_le_mul_of_nonneg_left (hz sub) (norm_nonneg _)
  · intro t ht
    exact (local_pull k u (g.field _ (backward ha ht))).smul ((a^2)⁻¹)
  intro t ht f cf kf hf
  let b := fun x : Space => (a^2) • x
  have cb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have support : tsupport (f ∘ b) ⊆ Dilation.back (SI.light*Λ) ⁻¹' W := by
    intro z hz
    have j := hf (tsupport_comp_subset_preimage f cb.continuous hz)
    change Dilation.back (a^2) (a^2 • z) ∈ Dilation.back (SI.light*Λ) ⁻¹' W at j
    rwa [Dilation.back,inv_smul_smul₀ k.ne'] at j
  have l := g.law _ (backward ha ht) _ (cf.comp cb) (kf.comp_smul k.ne') support
  change -testFlux (f ∘ b) r.system.E _ = testMass (f ∘ b) r.input.state.charge _ / _ at l
  have e : testFlux f (electric a r) t =
      a^2 * testFlux (f ∘ b) r.system.E (t/a^2) := by
    rw [testFlux,dilation k,testFlux,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [electric,rescale,inv_smul_smul₀ k.ne',map_smul,smul_eq_mul,Function.comp_def,b]
    rw [fderiv_comp_smul,smul_apply,smul_eq_mul]
    field_simp
  have m : testMass f (charge a r) t =
      a^4 * testMass (f ∘ b) r.input.state.charge (t/a^2) := by
    rw [testMass,dilation k,testMass,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [charge,inv_smul_smul₀ k.ne',Function.comp_apply,b]
    field_simp
  rw [e,m,← mul_neg,l,div_div_eq_mul_div]
  ring

end DiluteMaxwell
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
