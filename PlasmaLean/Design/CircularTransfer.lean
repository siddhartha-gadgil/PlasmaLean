/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularProfiles
public import PlasmaLean.Design.CircularDifferentials
public import PlasmaLean.Theory.Circular.MovingDerivative

/-! # Transfer a field perturbation along the reference trajectory to the action -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory
open scoped Topology

variable {p q : Poly} {θ x y : ℝ} {j : ℕ}

/-- Field comparison *on the old trajectory only*. The velocity change
can be nonzero at order j while both scalar changes vanish there. -/
structure Direct (g : Flow p π) (q : Poly) (x y : ℝ) (j : ℕ) (P : ℝ → Plane) : Prop where
  force : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
    ‖(e^j)⁻¹ • (speed q t (g.ray x y e t) - speed p t (g.ray x y e t)) - P t‖ < δ
  arc : Leading j (fun e t => arcAt q (t,g.ray x y e t)) (g.length x y) (fun _ => 0)
  mag : Leading j (fun e t => magAt q (t,g.ray x y e t)) (g.strength x y) (fun _ => 0)

theorem Leading.chain {A B C : ℝ → ℝ → ℝ} {V : ℝ → ℝ}
    (a : Leading j A B V) (b : Leading j B C (fun _ => 0)) : Leading j A C V := by
  intro δ hd
  filter_upwards [a _ (half_pos hd),b _ (half_pos hd)] with e he he' t ht
  rw [show A e t - C e t = (A e t-B e t)+(B e t-C e t) by ring,add_div,
    add_sub_right_comm]
  have h := he' t ht
  rw [sub_zero] at h
  exact (abs_add_le _ _).trans_lt (by linarith [he t ht])

theorem small_pair {T : ℝ} (g : Flow p T) (f : Flow q T)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (ih : IsHarmonic q) (iq : Seed.Fits q)
    (x y δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ‖f.ray x y e t‖ < δ ∧ ‖g.ray x y e t‖ < δ := by
  filter_upwards [f.ray_small ih iq x y δ hd,g.ray_small hh hp x y δ hd] with e hf hg t ht
  exact ⟨hf t ht,hg t ht⟩

theorem transfer (g : Flow p π) (f : Flow q π)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (ih : IsHarmonic q) (iq : Seed.Fits q)
    {P V : ℝ → Plane} (d : Direct g q x y j P) (cv : ContinuousOn V (Icc (-π) π))
    (diff : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      ‖(e^j)⁻¹ • (f.ray x y e t - g.ray x y e t) - V t‖ < δ) (θ : ℝ) :
    Leading j (f.length x y) (g.length x y) (fun t => (V t).1) ∧
    Leading j (f.gap θ x y) (g.gap θ x y) (fun t => (2-cos t)*(V t).1) := by
  have move (F : ℝ × Plane → ℝ) (hf : ∀ t, ContDiffAt ℝ 1 F (t,0))
      (D : ℝ → ℝ) (hd : ∀ t, fderiv ℝ F (t,0) (0,V t) = D t) :
      Leading j (fun e t => F (t,f.ray x y e t)) (fun e t => F (t,g.ray x y e t)) D := by
    intro δ hδ
    filter_upwards [FlowVariation.moving_derivative j isCompact_Icc (fun t _ => hf t)
      cv (g.small_pair f hh hp ih iq x y) diff δ hδ] with e he t ht
    have b := he t ht
    rwa [hd t,Real.norm_eq_abs,smul_eq_mul,inv_mul_eq_div] at b
  have a := move (arcAt q) (fun t => (differentials ih iq t).2.1)
    (fun t => (V t).1) (fun t => ((differentials ih iq t).2.2 (V t)).2)
  have b := move (magAt q) (fun t => (differentials ih iq t).1)
    (fun t => -(2-cos t)*(V t).1) (fun t => ((differentials ih iq t).2.2 (V t)).1)
  refine ⟨a.chain d.arc,?_⟩
  intro δ hd
  filter_upwards [b.chain d.mag δ hd] with e he t ht
  change |(2-cos θ-magAt q (t,f.ray x y e t) - (2-cos θ-g.strength x y e t)) / e^j -
    (2-cos t)*(V t).1| < δ
  rw [show 2-cos θ-magAt q (t,f.ray x y e t) - (2-cos θ-g.strength x y e t) =
    -(magAt q (t,f.ray x y e t)-g.strength x y e t) by ring, neg_div,
    ← neg_add', abs_neg]
  simpa only [neg_mul,sub_neg_eq_add] using he t ht

end PlasmaLean.Circular.Construction.Flow
