/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularExpansion
public import PlasmaLean.Theory.Circular.Align

/-! # Second-order data for the two profiles before alignment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory
open scoped Topology

variable {p : Poly}

def gapSlope (x y t : ℝ) := (2-cos t)*Linear.R x y t

theorem radial_regular (x y : ℝ) : ContDiff ℝ 1 (Linear.R x y) := by
  have c : ContDiff ℝ 1 (fun t => 2-cos t) := by fun_prop
  exact (show ContDiff ℝ 1 (X 3 (5/2) omega x y) by unfold X Rotation.u Rotation.v; fun_prop).div
    (c.sqrt (fun t => by linarith [cos_le_one t])) (fun t => (Control.strength t).ne')

theorem gapSlope_regular (x y : ℝ) : ContDiff ℝ 1 (gapSlope x y) :=
  (show ContDiff ℝ 1 (fun t => 2-cos t) by fun_prop).mul (radial_regular x y)

theorem raw_profiles (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (θ x y : ℝ) (W : ℝ → Plane) (h0 : W 0 = 0) (dw : ∀ t, HasDerivAt W
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,W t) + forcing p x y t) t) :
    let c := coeff (arcAt p) x y W
    let d := fun t => -coeff (magAt p) x y W t
    (Continuous c ∧ Expands (g.length x y) (fun _ => 1) (Linear.R x y) c) ∧
    (Continuous d ∧ Expands (g.gap θ x y) (fun t => cos t-cos θ) (gapSlope x y) d) := by
  obtain ⟨hc,lc⟩ := g.observable_expands hh hp x y W h0 dw (arcAt p) (fun t => (smooth_two hh hp t).2.2)
  obtain ⟨hd,md⟩ := g.observable_expands hh hp x y W h0 dw (magAt p) (fun t => (smooth_two hh hp t).2.1)
  refine ⟨⟨hc,?_⟩,⟨hd.neg,?_⟩⟩
  · intro δ hδ
    filter_upwards [lc δ hδ] with e he t ht
    have b : arcAt p (t,0) = 1 := by
      have u := (g.base hp x y t ht).2
      rw [length,g.ray_zero x y t ht] at u
      exact u
    have a := he t ht
    rw [b,((differentials hh hp t).2.2 _).2] at a
    exact a
  · intro δ hδ
    filter_upwards [md δ hδ] with e he t ht
    have b : magAt p (t,0) = 2-cos t := by simp [magAt,field,position,axis_strength hp]
    have a := he t ht
    rw [b,((differentials hh hp t).2.2 _).1] at a
    rw [← abs_neg]
    convert a using 2
    unfold gap gapSlope strength magAt displacement
    ring

theorem Expands.jacobian {A : ℝ → ℝ → ℝ} {b c : ℝ → ℝ}
    (h : Expands A (fun _ => 1) b c)
    (hc : ContinuousOn c (Icc (-π) π)) {d : ℝ → ℝ} (hd : ContinuousOn d (Icc (-π) π)) :
    Expands (fun e t => A e t * (1+e*d t)) (fun _ => 1)
      (fun t => b t+d t) (fun t => c t + b t*d t) := by
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨N,hn⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  intro δ hδ
  have small : ∀ᶠ e in 𝓝 (0:ℝ), |e| * |N| * (1+|M|) < δ/2 :=
    (show ContinuousAt (fun e : ℝ => |e| * |N| * (1+|M|)) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using half_pos hδ))
  filter_upwards [h 1 one_pos,h _ (half_pos hδ),small.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with e he he' es en t ht
  let r := (A e t-1-e*b t)/e^2
  have hr : |r| ≤ 1 + |M| := (norm_le_norm_sub_add r (c t)).trans
    (add_le_add (he t ht).le ((hm t ht).trans (le_abs_self M)))
  have bound : |e*d t*r| < δ/2 := by
    rw [abs_mul,abs_mul]
    exact lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left
      ((hn t ht).trans (le_abs_self N)) (abs_nonneg e)) hr (abs_nonneg _) (by positivity)) es
  have a := (abs_add_le _ _).trans_lt (add_lt_add (he' t ht) bound)
  rw [add_halves] at a
  have nz : e ≠ 0 := en
  convert a using 2
  unfold r
  field_simp
  ring

end PlasmaLean.Circular.Construction.Flow
