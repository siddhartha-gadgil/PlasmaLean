/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTracePulse

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace Spatial
open Average (V)
variable {φ ψ a : Base → ℝ} {b : Base → Grad} {x : Space} {T : ℝ}
  {w : Fin 6 → Space → ℝ} {m q : Fin 6 → ℝ} {D H : Flight.Field}
  {Y Z : ℝ → Total} {U G : Base → ℝ} {F : Base → Space}

/-- A short initial ramp removes the initial contribution exactly. -/
theorem ramp {v : ℝ} {A : Space → ℝ} (r : Lateral.Inputs x T v U F A G)
    {η : ℝ → ℝ} (c : ContDiff ℝ 1 η) (p : ∀ s, 0 ≤ η s) (z : η 0 = 0) :
    Lateral.Inputs x T v (fun y => U y * η y.2) (fun y => η y.2 • F y)
      0 (fun y => G y * η y.2 + U y * deriv η y.2) := by
  have e := c.continuous.comp (continuous_snd (X:=Space) (Y:=ℝ))
  have j := (c.continuous_deriv le_rfl).comp (continuous_snd (X:=Space) (Y:=ℝ))
  have l := cyl_mul r.error e
  have h := cyl_mul r.mass j
  refine ⟨?_,integrableOn_zero,(l.add h),r.density.mul e.measurable,cyl_mul r.mass e,
    fun q => mul_nonneg (r.pos _) (p _),?_⟩
  · intro φ a b d ca cb pos t0 off
    have sm := (Partials.smooth (φ:=φ) (a:=a) (b:=b) ⟨d,ca,cb⟩).continuous
    have i := r.law (fun y => η y.2 * φ y)
      (fun y => deriv η y.2 * φ y + η y.2 * a y) (fun y => η y.2 • b y)
      (fun y s => ⟨((c.differentiable one_ne_zero s).hasDerivAt).mul (d y s).1,
        (d y s).2.const_smul (η s)⟩) ((j.mul sm).add (e.mul ca)) (e.smul cb)
      (fun y t ht => mul_nonneg (p _) (pos _ _ ht)) (fun y => by rw [t0,mul_zero])
      (fun y s hs b => by rw [off y s hs b,mul_zero])
    dsimp only at i ⊢
    have ih := cyl_mul h sm
    have il := cyl_mul l sm
    have u := i.1.add ih
    have a1 := i.2
    simp only [z,zero_mul,mul_zero,integral_zero,zero_add] at a1
    have v := integral_add i.1 ih
    have eq : ∀ y : Base, (η y.2 • b y) (F y) = η y.2 * b y (F y) := fun _ => rfl
    have k1 := add_le_add a1 (le_refl (∫ y, U y * (deriv η ∘ Prod.snd) y * φ y
      ∂Lateral.cylinder x T))
    rw [← v] at k1
    constructor
    · exact u.congr (ae_of_all _ fun y => by
        simp only [Pi.add_apply,eq,Function.comp_apply,map_smul,smul_eq_mul]
        ring)
    simp only [Pi.zero_apply,zero_mul,integral_zero,zero_add,add_mul]
    erw [integral_add il ih]
    refine le_trans (le_of_eq ?_) (k1.trans_eq ?_)
    · apply integral_congr_ae
      filter_upwards with y
      simp only [eq,Function.comp_apply,map_smul,smul_eq_mul]
      ring
    · congr 1
      apply integral_congr_ae
      filter_upwards with y
      simp only [Function.comp_apply,mul_assoc]
  filter_upwards [r.speed] with y hy
  rw [norm_smul,Real.norm_of_nonneg (p _)]
  exact (mul_le_mul_of_nonneg_left hy (p _)).trans_eq (by ring)

end Spatial
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
