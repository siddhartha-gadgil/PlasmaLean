/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoFront
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyRecover

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

abbrev stages : Filter (ℝ × ℕ) := (atTop : Filter ℝ).curry (atTop : Filter ℕ)

theorem stage_left : Tendsto Prod.fst stages atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  rw [stages,eventually_curry_iff]
  exact (eventually_ge_atTop b).mono fun _ h => Eventually.of_forall fun _ => h

theorem stage_right : Tendsto Prod.snd stages atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  rw [stages,eventually_curry_iff]
  exact Eventually.of_forall fun _ => eventually_ge_atTop b

theorem stage_mul {f : ℕ → ℝ} (t : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun j => j.1 * f j.2) stages (𝓝 0) := by
  refine Tendsto.curry (f:=fun a b => a * f b) (Eventually.of_forall fun a => ?_)
  simpa using t.const_mul a

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem transfer {F E : ℝ × ℕ → X → ℝ} {G : X → ℝ}
    (g : Integrable G μ) (e : Tendsto (fun j => ∫ x, E j x ∂μ) stages (𝓝 0))
    (i : ∀ᶠ j in stages, Integrable (F j) μ ∧ Integrable (E j) μ ∧
      ∀ᵐ x ∂μ, |F j x - G x| ≤ E j x) :
    Tendsto (fun j => ∫ x, F j x ∂μ) stages (𝓝 (∫ x, G x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ e
  filter_upwards [i] with j ij
  rw [← integral_sub ij.1 g,Real.norm_eq_abs]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae (ij.1.sub g).abs ij.2.1 ij.2.2)

theorem discrepancy_bound (a b h R : ℝ) :
    |phi R (a-h) - (|b-h|)| ≤ |a-b| + |R⁻¹| := by
  have d := abs_sub_abs_le_abs_sub (a-h) (b-h)
  rw [sub_sub_sub_cancel_right] at d
  have u := abs_sub_abs_le_abs_sub (b-h) (a-h)
  rw [sub_sub_sub_cancel_right,abs_sub_comm b a] at u
  exact abs_le.mpr ⟨by linarith [abs_le_phi R (a-h),abs_nonneg R⁻¹],
    by linarith [phi_le R (a-h)]⟩

theorem product_limit [IsFiniteMeasure μ] {B : ℝ} {F : ℕ → X → ℝ} {G H W : X → ℝ}
    (w : ∀ᵐ x ∂μ, |W x| ≤ B)
    (g : Integrable (fun x => |G x-H x| * W x) μ)
    (a : ∀ j, Integrable (fun x => |F j x-G x|) μ)
    (i : ∀ R : ℝ, 0 < R → ∀ j, Integrable (fun x => phi R (F j x-H x) * W x) μ)
    (t : Tendsto (fun j => ∫ x, |F j x-G x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, phi j.1 (F j.2 x-H x) * W x ∂μ)
      stages (𝓝 (∫ x, |G x-H x| * W x ∂μ)) := by
  have p := (tendsto_inv_atTop_zero.comp stage_left).abs
  have l := ((t.comp stage_right).add (p.const_mul (μ.real univ))).mul_const B
  refine transfer (E:=fun j x => (|F j.2 x-G x| + |j.1⁻¹|) * B) g ?_ ?_
  · simp only [Function.comp_def,abs_zero,mul_zero,add_zero,zero_mul] at l
    apply l.congr
    intro j
    rw [integral_mul_const,integral_add (a _) (integrable_const _),integral_const,smul_eq_mul]
  filter_upwards [stage_left.eventually (eventually_gt_atTop 0)] with j hj
  refine ⟨i _ hj _,((a _).add (integrable_const _)).mul_const _,?_⟩
  filter_upwards [w] with x hx
  rw [← sub_mul,abs_mul]
  exact mul_le_mul (discrepancy_bound _ _ _ _) hx (abs_nonneg _) (by positivity)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
