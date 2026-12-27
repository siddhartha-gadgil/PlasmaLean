/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnElectricTest

/-! # Electric field on probes avoiding the incoming waves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Average (Spacetime)
open Kernel.Local.Reaction Planar
namespace Realization
variable {T e M P D Z L A : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

theorem weighted_ae {b : ℝ} {J : ℝ × ℝ → Space} {Y : Screen}
    {V : ℕ → ℝ × Space → Space} {ψ : ℝ × Space → ℝ}
    (ha : A < T)
    (he : ∀ᵐ x ∂strip T, Y (x.1,x.2 2) =
      (Line.electric 0 J (x.1,x.2 2),Line.magnetic 0 J (x.1,x.2 2)))
    (lift : ∀ᵐ x ∂tube A b, Tendsto (fun n => V n x) atTop (𝓝 (Line.electric H J (x.1,x.2 2))))
    (off : ∀ t x, x ∉ ball (0:Space) b → ψ (t,x) = 0)
    (free : ∀ t ∈ Ioc 0 A, ∀ x : Space, ψ (t,x) ≠ 0 → Line.electric H 0 (t,x 2) = 0) :
    ∀ᵐ x ∂strip A, Tendsto (fun n => ‖V n x‖ * ψ x)
      atTop (𝓝 (‖(Y (x.1,x.2 2)).1‖ * ψ x)) := by
  have time : ∀ᵐ x ∂strip A, x.1 ∈ Ioc 0 A :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  rw [tube_restrict] at lift
  have le : strip A ≤ strip T :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ha.le) le_rfl) le_rfl
  filter_upwards [time,(ae_restrict_iff' (measurable_snd measurableSet_ball)).mp lift,
    ae_mono le he] with x hx bb id
  by_cases w : ψ x = 0
  · simp only [w,mul_zero]; exact tendsto_const_nhds
  have h : x.2 ∈ ball (0:Space) b := by_contra fun n => w (off _ _ n)
  have a := bb h
  rw [id]
  have eq := (Line.split H J (x.1,x.2 2)).1
  rw [free x.1 hx x.2 w,zero_add] at eq
  rw [eq] at a
  exact a.norm.mul_const (ψ x)

theorem electric_ae (ha : A ∈ Ioo 0 T) {ψ : ℝ × Space → ℝ}
    (off : ∀ t x, x ∉ ball (0:Space) r.b → ψ (t,x) = 0)
    (free : ∀ t ∈ Ioc 0 A, ∀ x : Space, ψ (t,x) ≠ 0 → Line.electric H 0 (t,x 2) = 0) :
    ∀ᵐ x ∂strip A, Tendsto (fun n =>
      ‖(E (r.k ((r.z ∘ r.φ) n)) r.pt.le (r.u ((r.z ∘ r.φ) n))).val x.1 x.2‖ * ψ x)
      atTop (𝓝 (‖(r.Y (x.1,x.2 2)).1‖ * ψ x)) := by
  exact weighted_ae (J:=Kinetic.current e L (linePhase r.b r.g)) (Y:=r.Y)
    (V:=fun n x => (E (r.k ((r.z ∘ r.φ) n)) r.pt.le (r.u ((r.z ∘ r.φ) n))).val x.1 x.2)
    ha.2 (Column.line_ae r.solution.identify)
    ((r.lifted_fields ha.2).mono fun _ t => t.fst_nhds) off free

theorem electric_test (ha : A ∈ Ioo 0 T) {ψ : ℝ × Space → ℝ}
    (c : Continuous ψ) (k : HasCompactSupport ψ)
    (off : ∀ t x, x ∉ ball (0:Space) r.b → ψ (t,x) = 0)
    (free : ∀ t ∈ Ioc 0 A, ∀ x : Space, ψ (t,x) ≠ 0 → Line.electric H 0 (t,x 2) = 0) :
    Tendsto (fun n => ∫ t in (0:ℝ)..A, ∫ x,
      ‖(E (r.k ((r.z ∘ r.φ) n)) r.pt.le (r.u ((r.z ∘ r.φ) n))).val t x‖ * ψ (t,x))
      atTop (𝓝 (∫ x, ‖(r.Y (x.1,x.2 2)).1‖ * ψ x ∂strip A)) := by
  let G (n : ℕ) := E (r.k ((r.z ∘ r.φ) n)) r.pt.le (r.u ((r.z ∘ r.φ) n))
  let g (n : ℕ) := fun x : ℝ × Space => ‖(G n).val x.1 x.2‖ * ψ x
  have cg (n) : Continuous (g n) := (G n).cont.norm.mul c
  have sub : strip A ≤ volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have ig (n) : Integrable (g n) (strip A) :=
    ((cg n).integrable_of_hasCompactSupport k.mul_left).mono_measure sub
  have time : ∀ᵐ x ∂strip A, x.1 ∈ Ioc 0 A :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have i := ((c.integrable_of_hasCompactSupport k).mono_measure sub).norm.const_mul
    (ceiling (charges e) M r.N D L T)
  suffices Tendsto (fun n => ∫ x, g n x ∂strip A) atTop
      (𝓝 (∫ x, ‖(r.Y (x.1,x.2 2)).1‖ * ψ x ∂strip A)) by
    apply this.congr'
    filter_upwards with n
    rw [intervalIntegral.integral_of_le ha.1.le,strip,integral_prod _ (ig n)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun n => (cg n).aestronglyMeasurable) ?_ i ?_
  · filter_upwards [r.field_bound] with n hn
    filter_upwards [time] with x hx
    change ‖‖(G n).val x.1 x.2‖ * ψ x‖ ≤ _ * ‖ψ x‖
    rw [norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
    by_cases h : x.2 ∈ ball (0:Space) r.b
    · exact mul_le_mul_of_nonneg_right (hn x.1 ⟨hx.1.le,hx.2.trans ha.2.le⟩ x.2
        (closedBall_subset_closedBall (by linarith [r.span,r.space,r.pt,r.pz])
          (ball_subset_closedBall h))).1 (norm_nonneg _)
    rw [off _ _ h,norm_zero,mul_zero,mul_zero]
  exact r.electric_ae ha off free

end Realization
end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
