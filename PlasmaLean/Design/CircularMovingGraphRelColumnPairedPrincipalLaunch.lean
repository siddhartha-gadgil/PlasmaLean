/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedPrincipalActual

/-! # Recovering the initial two-point entropy from both prescribed traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Absorption

open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal

variable {T η P₀ Λ : ℝ} {S : Set Y} {W W' : ℝ → Y × Y → ℝ}
    {e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}

theorem paired_slice_int {U : ℝ → Y × Y → ℝ} (m : Confined T U)
    {K : Set (Y × Y)} (k : IsCompact K) {t : ℝ} (h : t ∈ Icc 0 T)
    (off : ∀ x ∉ K, U t x = 0) : Integrable (U t) := by
  obtain ⟨B,_,u⟩ := m.bound k
  rw [← integrableOn_iff_integrable_of_support_subset
    (show Function.support (U t) ⊆ K from fun x hx => by_contra fun l => hx (off x l))]
  exact IntegrableOn.of_bound k.measure_lt_top
    m.meas.of_uncurry_left.aestronglyMeasurable B
    ((ae_restrict_mem k.measurableSet).mono (u t h))

private theorem static_seed (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6) :
    Confined 1 (fun _ => Translate.seedProfile l r₀ Z i) := by
  obtain ⟨N,u,v⟩ := Translate.seedProfile_uniform l r₀
  exact Confined.of_bound ((Translate.seedProfile_meas l r₀ Z i).comp measurable_snd)
    (fun _ _ => Translate.seedProfile_bound u v Z i)

private theorem static_average (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6)
    {u v : ℝ} (p : 0 < u) (q : 0 < v) :
    Confined 1 (fun _ => averagedStart l r₀ Z i u v) := by
  have j : averagedStart l r₀ Z i u v =
      sweep (Translate.seedProfile l r₀ Z i) (rectangle u v) :=
    funext (Translate.seed_start l r₀ Z i p q)
  rw [j]
  exact (static_seed l r₀ Z i).smooth (rectangle_smooth _ _).continuous (rectangle_compact p q)

namespace Test

variable (a : Test T η P₀ Λ S W W') (p : 0 ≤ T)
include a p

private theorem launch_int {F : Y → ℝ} (m : Confined 1 (fun _ => F)) :
    Integrable (fun x : Y × Y =>
      W 0 x * phi (radius η x.1) (increment η F x)) := by
  have u := (a.smooth 0 ⟨le_rfl,p⟩).continuous
  have h := (Confined.spatial u).mul ((m.increment_pair η).radial_scale
    (radius_smooth η).continuous (radius_pos η) phi_smooth)
  exact paired_slice_int h (a.compact.prod a.compact) (t:=0) ⟨le_rfl,zero_le_one⟩
    (fun x hx => by simp only [(a.off 0 ⟨le_rfl,p⟩ x hx).1,zero_mul])

theorem launch_actual (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6) :
    Integrable (fun x : Y × Y =>
      W 0 x * phi (radius η x.1) (increment η (Translate.seedProfile l r₀ Z i) x)) :=
  a.launch_int p (static_seed l r₀ Z i)

theorem launch_smoothed (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Integrable (fun x : Y × Y =>
      W 0 x * phi (radius η x.1) (increment η (averagedStart l r₀ Z i u v) x)) :=
  a.launch_int p (static_average l r₀ Z i hu hv)

/-- Recovery at the initial time uses the exact initial traces and
the static convolution estimate, independent of the spacetime limit. -/
theorem launch_path (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6)
    (b : Translate.ScalePath) :
    Tendsto (fun j => ∫ x,
      |W 0 x * phi (radius η x.1)
          (increment η (averagedStart l r₀ Z i (b.a j*b.δ j) (b.δ j)) x) -
       W 0 x * phi (radius η x.1) (increment η (Translate.seedProfile l r₀ Z i) x)|)
      atTop (𝓝 0) := by
  let F j := averagedStart l r₀ Z i (b.a j*b.δ j) (b.δ j)
  let G := Translate.seedProfile l r₀ Z i
  let D := fun j (_ : ℝ) y => F j y - G y
  let B := fun (_ : ℝ) x => |W 0 x|
  have c : Confined 1 B := Confined.spatial (a.smooth 0 ⟨le_rfl,p⟩).continuous.abs
  have e (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) (x : Y × Y) (hx : x ∉ S ×ˢ S) : B t x = 0 := by
    simp only [B,(a.off 0 ⟨le_rfl,p⟩ x hx).1,abs_zero]
  have f (j : ℕ) := static_average l r₀ Z i (mul_pos (b.window j).1 (b.positive j))
    (b.positive j)
  have d (j : ℕ) : Confined 1 (D j) := (f j).sub (static_seed l r₀ Z i)
  have l₀ : Tendsto (fun j => ∫ t in Ioc (0:ℝ) 1, ∫ y in S, |D j t y|) atTop (𝓝 0) := by
    simpa only [D,F,G,averagedStart,setIntegral_const,Real.volume_real_Ioc,sub_zero,
      max_eq_left zero_le_one,one_smul,pow_one] using b.initial l r₀ Z i a.compact (Or.inl rfl)
  have v := paired_abs_limit a.compact c e (a.band 0 ⟨le_rfl,p⟩).width d l₀
  have z : Tendsto (fun j => ∫ x, |W 0 x| * |increment η (D j 0) x|) atTop (𝓝 0) := by
    simpa only [D,B,setIntegral_const,Real.volume_real_Ioc,sub_zero,
      max_eq_left zero_le_one,one_smul] using v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro j
  have h := c.mul (((d j).increment_pair η).through continuous_abs)
  have y := paired_slice_int h (a.compact.prod a.compact) (t:=0) ⟨le_rfl,zero_le_one⟩
    (fun x hx => by rw [e 0 ⟨le_rfl,zero_le_one⟩ x hx,zero_mul])
  refine integral_mono (((a.launch_int p (f j)).sub (a.launch_actual p l r₀ Z i)).abs) y ?_
  intro x
  change |W 0 x * phi (radius η x.1) (increment η (F j) x) -
    W 0 x * phi (radius η x.1) (increment η G x)| ≤
    |W 0 x| * |increment η (fun y => F j y - G y) x|
  rw [← mul_sub,abs_mul,← increment_sub]
  exact mul_le_mul_of_nonneg_left (phi_lipschitz (radius_pos η x.1) _ _) (abs_nonneg _)

theorem launch_limit (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6)
    (b : Translate.ScalePath) :
    Tendsto (fun j => ∫ x, W 0 x * phi (radius η x.1)
        (increment η (averagedStart l r₀ Z i (b.a j*b.δ j) (b.δ j)) x))
      atTop (𝓝 (∫ x, W 0 x * phi (radius η x.1)
        (increment η (Translate.seedProfile l r₀ Z i) x))) := by
  apply tendsto_sub_nhds_zero_iff.mp
  refine squeeze_zero_norm ?_ (a.launch_path p l r₀ Z i b)
  intro j
  have f := a.launch_smoothed p l r₀ Z i (mul_pos (b.window j).1 (b.positive j))
    (b.positive j)
  rw [Real.norm_eq_abs,← integral_sub f (a.launch_actual p l r₀ Z i)]
  exact abs_integral_le_integral_abs

end Test

end Absorption
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
