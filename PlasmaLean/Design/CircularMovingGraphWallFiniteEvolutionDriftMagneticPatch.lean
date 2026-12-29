/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftMagneticRate

/-! # Simultaneous relative-density and magnetic change on an open ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

variable {h β : ℝ}

/-- Relative density has signed slope `b` to within one quarter.
The magnetic lower bound concerns actual pushed fields at the
positions of the same label at the two times. -/
def Changing (P : ℝ → Space ≃ₜ Space) (B : Space → Space) (b β : ℝ)
    (I : Set ℝ) (D : Set Space) :=
  ∀ t ∈ I, ∀ s ∈ I, s < t → ∀ y ∈ D,
    |density (P t) (P t y) - density (P s) (P s y) - (t-s)*b| ≤ |b|/4 * (t-s) ∧
    (t-s) * (|b| * β/4) < ‖pushField (P t) B (P t y) - pushField (P s) B (P s y)‖

theorem Changing.restrict {I' : Set ℝ} {b : ℝ} (a : Changing P B b β I D)
    (k : I' ⊆ I) (j : E ⊆ D) : Changing P B b β I' E :=
  fun _ ht _ hs st _ hy => a _ (k ht) _ (k hs) st _ (j hy)

theorem changing_ball (d : Cut φ D E) (p : 0 < β) (o : IsOpen E) (u : Side (E \ D) B)
    (a : Transverse c (B x) (β/2)) (hx : x ∈ E \ closure D)
    (r : Regular P) (e : P 0 = Homeomorph.refl _) (w : Material.velocity P 0 = ramp φ c)
    (pt : 0 < T) (j : ∀ t ∈ Icc 0 T, ∀ x, 0 < J P t x)
    {b : ℝ} (k : fieldDiv (ramp φ c) x = -b) (n : b ≠ 0) :
    ∃ τ ∈ Ioc 0 T, ∃ R > 0, ball x R ⊆ E \ closure D ∧
      Changing P B b β (Icc 0 τ) (ball x R) := by
  have op := o.sdiff (isClosed_closure (s := D))
  have q := abs_pos.mpr n
  have l := a.lower d w (k.trans_ne (neg_ne_zero.mpr n))
  rw [k,abs_neg] at l
  obtain ⟨V,ov,m,g⟩ := u.ext
  have v : x ∈ E \ D := ⟨hx.1,fun z => hx.2 (subset_closure z)⟩
  have f := field_smooth r e (g.contDiffAt (ov.mem_nhds (m (subset_closure v))))
  have nz := norm_pos_iff.mp ((mul_pos q (half_pos p)).trans_le l)
  have z := separation_near f one_ne_zero (field_launch r e x B) nz
  obtain ⟨τ,t₀,R,oR,i,hB⟩ := separation_box pt hx op z
  obtain ⟨σ,t₁,S,oS,lS,hN⟩ := density_secants r e op hx t₀.1
    (by positivity : 0 < |b|/4)
  refine ⟨σ,⟨t₁.1,t₁.2.trans t₀.2⟩,min R S,lt_min oR oS,
    (ball_subset_ball (min_le_right _ _)).trans lS,?_⟩
  intro t ht s hs st y hy
  constructor
  · have z := hN t ht s hs y (ball_subset_ball (min_le_right _ _) hy)
    rw [w,k,neg_neg,abs_of_pos (sub_pos.mpr st)] at z
    exact z
  have inc := Icc_subset_Icc_right (b := 0) t₁.2
  have inc' := Icc_subset_Icc_right (b := 0) t₀.2
  have z := hB t (inc ht) s (inc hs) y (ball_subset_ball (min_le_left _ _) hy) st.ne'
  change |t-s| * (‖fluxRate P B x‖/2) <
    ‖materialField P B t y - materialField P B s y‖ at z
  rw [material_eq B (j _ (inc' (inc ht)) y),material_eq B (j _ (inc' (inc hs)) y),
    abs_of_pos (sub_pos.mpr st)] at z
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [l]) (sub_nonneg.mpr st.le)) z

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
