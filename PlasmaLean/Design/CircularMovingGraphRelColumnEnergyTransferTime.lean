/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyTransferIntegral

/-! # Joint integrability in time and both kinetic coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Energy

open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction
open Change.Harmonic Translate
open scoped NNReal

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {α η h R ε a b : ℝ} {W : ℝ → Y × Y → ℝ} {χ : Y → ℝ} {u v : ℝ → ℝ}

theorem rotation_sum_confined (i : Fin 6) (pa : 0 < a) (pb : 0 < b) :
    Confined T (fun t x => ∑ j, rotation j (averaged r i a b t) x ^ 2) := by
  have q (j : Fin 3) : Confined T (fun t => rotation j (averaged r i a b t)) :=
    (confined_phase r i).first (rectangle_smooth _ _) (rectangle_compact pa pb)
      (species_local r i) (Confined.spatial (tangent_smooth j).continuous)
  exact Confined.sum _ (fun j => (q j).pow 2)

/-- Space-time integrability needs just an annular multiplier. The
uniform one-point estimate supplies its size separately. -/
theorem annular_rate (c : Annulus h R χ) (d₀ : Change.Harmonic.Profile u)
    (i : Fin 6) (α : ℝ) (pa : 0 < a) (pb : 0 < b) :
    IntegrableOn (rateIntegral r i α a b (Change.Harmonic.weight χ u)) (Ioc 0 T) := by
  let V := Change.Harmonic.weight χ u
  have g : Continuous (fun y => V y * (α / ‖y.2‖^3)) := by
    have eq : (fun y => V y * (α / ‖y.2‖^3)) = fun y => V y * softRate α h y.2 := by
      funext y
      rcases lt_or_ge ‖y.2‖ h with l|l
      · simp [V,Change.Harmonic.weight,c.off y l]
      rw [softRate_eq α c.pos l]
    rw [eq]
    exact (Change.Harmonic.weight_smooth c d₀.smooth).continuous.mul
      ((softRate_smooth _ _).continuous.comp continuous_snd)
  have d₁ : Confined T (fun t => dissipation α V (averaged r i a b t)) :=
    (Confined.spatial g).mul (rotation_sum_confined r i pa pb)
  apply (d₁.joint c.compact.isCompact ?_).integral_prod_left
  intro t _ x hx
  simp [dissipation,V,Change.Harmonic.weight,image_eq_zero_of_notMem_tsupport hx]

def secondCost (i : Fin 6) (α a b : ℝ) (W : ℝ → Y × Y → ℝ) (t : ℝ) :=
  primed α (W t) (averaged r i a b t)

theorem secondCost_meas (i : Fin 6) (α : ℝ) (pa : 0 < a) (pb : 0 < b)
    (m : Measurable (Function.uncurry W)) :
    Measurable (Function.uncurry (secondCost r i α a b W)) := by
  have p : Measurable (fun z : ℝ × Y × Y => ‖z.2.1.2‖) := measurable_snd.fst.snd.norm
  have q : Measurable (fun z : ℝ × Y × Y => (z.1,z.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have g := (rotation_sum_confined r i pa pb).meas.comp q
  exact ((m.mul (measurable_const.div (p.pow_const 3))).div p).mul g

private theorem joint_cost {F : ℝ → Y × Y → ℝ} {G : ℝ → ℝ}
    (m : Measurable (Function.uncurry F)) (d : IntegrableOn G (Ioc 0 T))
    (l : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (∀ x, 0 ≤ F t x) ∧ Integrable (F t) ∧
      (∫ x, F t x) ≤ G t) :
    Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 T)).prod volume) ∧
      IntegrableOn (fun t => ∫ x, F t x) (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, ∫ x, F t x) ≤ ∫ t in Ioc 0 T, G t := by
  have a : IntegrableOn (fun t => ∫ x, F t x) (Ioc 0 T) := by
    apply Integrable.mono' d m.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    filter_upwards [l] with t q
    rw [Real.norm_of_nonneg (integral_nonneg (q.1))]
    exact q.2.2
  refine ⟨(integrable_prod_iff m.aestronglyMeasurable).mpr
    ⟨l.mono (fun _ q => q.2.1),Integrable.congr a ?_⟩,a,integral_mono_ae a d
      (l.mono fun _ q => q.2.2)⟩
  filter_upwards [l] with t q
  exact integral_congr_ae (ae_of_all _ fun y => (Real.norm_of_nonneg (q.1 y)).symm)

/-- Joint integrability and the transfer estimate for a measurable
time-dependent two-point weight along the realized kinetic trajectory. -/
theorem primed_time (c : Annulus h R χ) (d₀ : Change.Harmonic.Profile u)
    (j : RadialMove v u) (i : Fin 6) (pa : 0 < a) (pb : 0 < b)
    (p : 0 < η) (s : η ≤ 1) (n : 0 ≤ α) (m : Measurable (Function.uncurry W))
    (w : ∀ᵐ t ∂volume.restrict (Ioc 0 T), SecondWeight η χ v (W t)) :
    Integrable (Function.uncurry (secondCost r i α a b W))
        ((volume.restrict (Ioc 0 T)).prod volume) ∧
      IntegrableOn (fun t => ∫ x, secondCost r i α a b W t x) (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, ∫ x, secondCost r i α a b W t x) ≤ transferFactor *
        ∫ t in Ioc 0 T, rateIntegral r i α a b (Change.Harmonic.weight χ u) t := by
  have g := (annular_rate r c d₀ i α pa pb).const_mul transferFactor
  rw [← integral_const_mul]
  apply joint_cost (secondCost_meas r i α pa pb m) g
  filter_upwards [w] with t wt
  exact ⟨fun x => primed_nonneg n (wt.nonneg x),
    primed_integral c d₀ j wt p s n m.of_uncurry_left (averaged_smooth r i pa pb t)⟩

end Energy
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
