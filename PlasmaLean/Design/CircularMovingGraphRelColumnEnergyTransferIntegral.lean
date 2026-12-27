/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyTransfer

/-! # Integrating the second-point bound without a separation-scale loss -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Energy

open Change.Harmonic

variable {α η h R ε : ℝ} {W : Y × Y → ℝ} {U χ : Y → ℝ} {u v : ℝ → ℝ}

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

/-- Integration in the unprimed coordinate removes exactly one
mass-one kernel, even if the remaining factor is signed. -/
theorem second_integral {f : Y → ℝ} (i : Integrable f) (p : 0 < η) :
    Integrable (fun x : Y × Y => rectangle η η (x.2-x.1) * f x.2) ∧
      (∫ x : Y × Y, rectangle η η (x.2-x.1) * f x.2) = ∫ y, f y := by
  let F := fun x : Y × Y => rectangle η η (x.2-x.1) * f x.2
  have d : AEStronglyMeasurable F ((volume : Measure Y).prod volume) :=
    (((rectangle_smooth η η).continuous.comp
      (continuous_snd.sub continuous_fst)).aestronglyMeasurable).mul
      (i.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have b : Integrable F ((volume : Measure Y).prod volume) := by
    refine (integrable_prod_iff' d).mpr ⟨ae_of_all _ (fun y =>
      ((rectangle_integrable p p).comp_sub_left y).mul_const (f y)),?_⟩
    simp only [F,norm_mul,Real.norm_of_nonneg (rectangle_nonneg p p _),integral_mul_const,
      integral_sub_left_eq_self,rectangle_integral p p,one_mul]
    exact i.norm
  refine ⟨b,(integral_prod_symm F b).trans ?_⟩
  simp only [F,integral_mul_const,integral_sub_left_eq_self,rectangle_integral p p,one_mul]

/-- The cutoff kills the singular coefficient near zero. -/
theorem radial_integrable (c : Annulus h R χ) (d : Change.Harmonic.Profile u)
    (α : ℝ) (l : ContDiff ℝ ∞ U) :
    Integrable (dissipation α (Change.Harmonic.weight χ u) U) := by
  let F := Change.Harmonic.weight χ u
  have g : Continuous (fun y => F y * (α / ‖y.2‖^3)) := by
    have eq : (fun y => F y * (α / ‖y.2‖^3)) = fun y => F y * softRate α h y.2 := by
      funext y
      rcases lt_or_ge ‖y.2‖ h with a|a
      · simp [F,Change.Harmonic.weight,c.off y a]
      rw [softRate_eq α c.pos a]
    rw [eq]
    exact (Change.Harmonic.weight_smooth c d.smooth).continuous.mul
      ((softRate_smooth _ _).continuous.comp continuous_snd)
  exact (g.mul (continuous_finsetSum _ fun j _ =>
    (rotation_smooth l j).continuous.pow 2)).integrable_of_hasCompactSupport
      ((weight_compact c u).mul_right.mul_right)

theorem primed_meas (α : ℝ) (m : Measurable W) (l : ContDiff ℝ ∞ U) :
    Measurable (primed α W U) := by
  have p : Measurable (fun x : Y × Y => ‖x.1.2‖) := measurable_fst.snd.norm
  have s : Continuous (fun y => ∑ j, rotation j U y ^ 2) :=
    continuous_finsetSum _ fun j _ => (rotation_smooth l j).continuous.pow 2
  exact ((m.mul (measurable_const.div (p.pow_const 3))).div p).mul
    (s.measurable.comp measurable_snd)

theorem primed_integral (c : Annulus h R χ) (d : Change.Harmonic.Profile u)
    (j : RadialMove v u) (a : SecondWeight η χ v W) (p : 0 < η) (s : η ≤ 1)
    (n : 0 ≤ α) (m : Measurable W) (l : ContDiff ℝ ∞ U) :
    Integrable (primed α W U) ∧
      (∫ x, primed α W U x) ≤ transferFactor *
        ∫ y, dissipation α (Change.Harmonic.weight χ u) U y := by
  obtain ⟨i,b⟩ := second_integral (radial_integrable c d α l) p
  have f := i.const_mul transferFactor
  have q := primed_point c d j a p s n U
  have r : Integrable (primed α W U) :=
    f.mono' (primed_meas α m l).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (primed_nonneg n (a.nonneg x))]
      exact q x)
  refine ⟨r,(integral_mono r f q).trans_eq ?_⟩
  rw [integral_const_mul,b]

theorem primed_singular (c : Annulus h R χ) (a : SecondWeight η χ (w ε) W)
    (p : 0 < η) (s : η ≤ 1) (n : 0 ≤ α) (m : Measurable W) (l : ContDiff ℝ ∞ U) :
    Integrable (primed α W U) ∧
      (∫ x, primed α W U x) ≤ transferFactor *
        ∫ y, dissipation α (Change.Harmonic.weight χ (singular ε)) U y :=
  primed_integral c (inverse_profile ε) (singular_move ε) a p s n m l

theorem primed_floor (c : Annulus h R χ) (a : SecondWeight η χ (fun _ => 1) W)
    (p : 0 < η) (s : η ≤ 1) (n : 0 ≤ α) (m : Measurable W) (l : ContDiff ℝ ∞ U) :
    Integrable (primed α W U) ∧
      (∫ x, primed α W U x) ≤ transferFactor *
        ∫ y, dissipation α (Change.Harmonic.weight χ (fun r => r⁻¹)) U y :=
  primed_integral c floor_profile floor_move a p s n m l

end Energy
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
