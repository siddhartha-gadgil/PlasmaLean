/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformAligned

/-! # Truncation of phase representatives at variable stop times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Sample Spatial
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

open Rel.Kernel.Local.Reaction

theorem rep_during {i : Fin 6} {F : Spacetime → Space → ℝ}
    (r : Represents T i f (Function.uncurry F)) :
    Represents T i f (Function.uncurry (during T F)) := by
  have a : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [r,a] with t ht it
  filter_upwards [ht] with x hx
  filter_upwards [hx] with y hy
  rw [Function.uncurry,during_eq (show WithLp.toLp 2 (t,x) ∈ Pulse.slab T from it)]
  exact hy

theorem observed_during {t A : ℝ} {X : Set Space} {Y : Fin 6 → Spacetime → Space → ℝ}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f) (pd : 0 < δ)
    (pt : 0 ≤ t) (lt : t ≤ T) (b : Space)
    (v : ∀ s ∈ Icc 0 T, ∀ x,
      ‖(k.observe (extend p u s) x,D.val s x)‖ ≤ A)
    (rep : ∀ i, Represents T i f (Function.uncurry (Y i))) :
    Observed q m pm h ((‖Transport.electric‖+‖Transport.magnetic‖)*A) t ρ M N X
      (fun i x => during T (Y i) (move b x)) := by
  apply Observed.of_pulse r pd pt lt b _ (fun i => rep_during (rep i))
  intro s hs x _
  let U : Transport.Values := (k.observe (extend p u s) x,D.val s x)
  have l : ‖U‖ ≤ A := v s (Icc_subset_Icc_right lt hs) x
  have b := add_le_add (Transport.electric.le_opNorm U) (Transport.magnetic.le_opNorm U)
  rw [← add_mul] at b
  have z := b.trans (mul_le_mul_of_nonneg_left l (by positivity))
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans z,
    (le_add_of_nonneg_left (norm_nonneg _)).trans z⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
