/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallInnerEstimate

/-! # Nonzero normal motion forces positive magnetic cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open PhaseData Metric Filter Topology


namespace CurvedFace

theorem positive_mass (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space} (m : SmoothPath Φ)
    (ne : i.normalSpeed Φ ≠ 0) : 0 < massAt i Φ := by
  obtain ⟨q,hq⟩ := Function.ne_iff.mp ne
  obtain ⟨p,hp,e⟩ := i.tube_cell 0 q
  have eq : i.toTestFace.map p = i.toTestFace.map q := by simpa [tube,ray] using e
  have speed : i.normalSpeed Φ p ≠ 0 := by
    obtain ⟨k,l,h⟩ := i.emb.injective p q eq
    let v : Plane := (2*π*k,2*π*l)
    have per (z) : i.toTestFace.map (z+v) = i.toTestFace.map z :=
      periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ z k l
    change q = p + v at h
    change i.normalSpeed Φ q ≠ 0 at hq
    rw [h] at hq
    simpa only [normalSpeed,per,i.per v per] using hq
  let f := i.weighted (i.density (i.normalSpeed Φ))
  have cf : Continuous f := ((Complex.continuous_ofReal.comp (jac_cont i.toClockFace)).mul
    (i.speed_continuous m)).mul i.speed_form.continuous
  have nf : f p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (jac_positive i.toClockFace p).ne') speed)
      (Complex.ofReal_ne_zero.mpr (i.pos.trans_le (i.le p)).ne')
  change 0 < faceCost f
  rw [faceCost_real]
  have c : Continuous (fun x : ℝ => ∫ y in (0:ℝ)..2*π, ‖f (x,y)‖^2) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact cf.norm.pow 2
  refine mul_pos (by positivity) (intervalIntegral.integral_pos two_pi_pos c.continuousOn
    (fun x _ => intervalIntegral.integral_nonneg two_pi_pos.le (fun _ _ => sq_nonneg _))
    ⟨p.1,hp.1,?_⟩)
  exact intervalIntegral.integral_pos two_pi_pos
    ((cf.comp (continuous_const.prodMk continuous_id)).norm.pow 2).continuousOn
    (fun _ _ => sq_nonneg _) ⟨p.2,hp.2,pow_pos (norm_pos_iff.mpr nf) 2⟩

end CurvedFace

theorem positive_magnetic {j i : CurvedFace} {Ψ Χ : ℝ → Space ≃ₜ Space} {τ E : ℝ}
    (m : SmoothPath Ψ) (n : SmoothPath Χ) (pt : 0 < τ)
    (bd : massAt j Ψ + massAt i Χ ≤ τ * E)
    (ne : j.normalSpeed Ψ ≠ 0 ∨ i.normalSpeed Χ ≠ 0) : 0 < E := by
  have pos : 0 < massAt j Ψ + massAt i Χ := by
    rcases ne with h|h
    · exact add_pos_of_pos_of_nonneg (j.positive_mass m h) (massAt_nonneg i n)
    exact add_pos_of_nonneg_of_pos (massAt_nonneg j m) (i.positive_mass n h)
  exact pos_of_mul_pos_right (pos.trans_le bd) pt.le

theorem positive_normal_growth {j i : CurvedFace} {Ψ Χ : ℝ → Space ≃ₜ Space}
    {τ E P W : ℝ} {Δ : ℝ → ℝ} (m : SmoothPath Ψ) (n : SmoothPath Χ) (pt : 0 < τ)
    (bd : massAt j Ψ + massAt i Χ ≤ τ * E) (hp : 0 ≤ P) (low : E/2 + P ≤ W)
    (lim : Tendsto (fun s => Δ s / s^2) (𝓝[≠] 0) (𝓝 W))
    (ne : j.normalSpeed Ψ ≠ 0 ∨ i.normalSpeed Χ ≠ 0) :
    0 < W ∧ ∀ᶠ s in 𝓝[≠] (0:ℝ), 0 < W/2*s^2 ∧ W/2*s^2 < Δ s := by
  have pe := positive_magnetic m n pt bd ne
  have pw := (add_pos_of_pos_of_nonneg (half_pos pe) hp).trans_le low
  refine ⟨pw,?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds (half_lt_self pw)),self_mem_nhdsWithin]
    with s hs nz
  have ps := sq_pos_of_ne_zero (show s ≠ 0 from nz)
  exact ⟨mul_pos (half_pos pw) ps,(lt_div_iff₀ ps).mp hs⟩

end PlasmaLean.Circular.Construction.Flow.Persist
