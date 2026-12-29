/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyJetModulus
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyLimitMotion

/-! # Uniform convergence of Eulerian derivatives at paired points -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

variable {D E : Set Space} {φ : Space → ℝ} {B F : Space → Space}
    {L τ ε : ℝ} {P : ℝ → ℝ → Space ≃ₜ Space} {Z : ℝ → ℝ → Profile MHD.Index}

/-- A common tolerance on spatial coordinates of all derivatives up
to order four. At a sheet the two representatives are kept separate. -/
structure JetControl (D : Set Space) (B : Space → Space) (P : ℝ → Space ≃ₜ Space)
    (I : Set ℝ) (ε : ℝ) : Prop where
  shell : ∀ t ∈ I, ∀ x : Space, ∀ i, ∀ w ∈ words 4,
    |Limit.jet (MHD.physical B P t) i w (P t x) - Limit.jet (MHD.quiet B t) i w x| <
      ε * (1 + |Limit.jet (MHD.quiet B t) i w x|)
  core : ∀ t ∈ I, ∀ x ∈ closure D, ∀ F : Space → Space, ∀ i, ∀ w ∈ words 4,
    |Limit.jet (MHD.physical F P t) i w (P t x) - Limit.jet (MHD.quiet F t) i w x| <
      ε * (1 + |Limit.jet (MHD.quiet F t) i w x|)

variable (d : Drift.Cut φ D E) (pL : 0 < L) (pt : 0 < τ)
    (s : Side (E \ closure D) B) (o : IsOpen E)
    (r : ∀ k ∈ Icc (-L) L, Run φ k (Icc 0 τ) B (P k) (Z k))
    (e : EquilibriumLimit φ B Z τ)
include d pL pt s o r e

theorem jets_close (p : 0 < ε) :
    ∀ᶠ k in 𝓝 (0:ℝ), JetControl D B (P k) (Icc 0 τ) ε := by
  obtain ⟨η,q,j⟩ := Drift.background_modulus d (o.sdiff isClosed_closure)
    s d.shell_band (half_pos p)
  obtain ⟨δ,m,z⟩ := e _ (half_pos p)
  have u := uniqueDiffOn_Icc pt
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr pL) pL,close_positions d pL pt r e q,
    Ioo_mem_nhds (neg_lt_zero.mpr m) m,affine_modulus τ d.compact p] with k hk a b f
  have h := r k hk
  have high (t) (ht : t ∈ Icc 0 τ) (x : Space) (hx : 25/32 < φ x)
      (F : Space → Space) (i : MHD.Index) (w : Limit.Word) (hw : w ∈ words 4) :
      |Limit.jet (MHD.physical F (P k) t) i w (P k t x) - Limit.jet (MHD.quiet F t) i w x| <
        ε * (1 + |Limit.jet (MHD.quiet F t) i w x|) := by
    rw [h.affine_difference d.smooth.continuous ht (u _ ht) hx]
    exact f i w hw t ht x (subset_tsupport _ (show φ x ≠ 0 from
      (lt_trans (by norm_num) hx).ne')) F
  constructor
  · intro t ht x i w hw
    have y := h.slice t ht
    by_cases n : x ∈ Drift.transition φ
    · have l := y.image_transition (mem_image_of_mem _ n)
      have g := (h.layer_eq ht).eventuallyEq_of_mem (d.testing_open.mem_nhds l)
      rw [MHD.jet_equal g]
      have t' : t ∈ Icc (-τ) τ := ⟨(neg_nonpos.mpr pt.le).trans ht.1,ht.2⟩
      have b' := Drift.testing_sub _ l
      have x' : x ∈ Drift.band φ (1/8) (7/8) :=
        ⟨by linarith only [n.1],by linarith only [n.2]⟩
      have p₁ := z _ (abs_lt.mpr b) i w hw t t' _ b'
      have p₂ := j i w hw t _ (Drift.in_buffer b') _ (Drift.in_buffer x') (a t ht x)
      refine ((abs_sub_le _ _ _).trans_lt ((add_lt_add p₁ p₂).trans_eq
        (add_halves ε))).trans_le ?_
      exact le_mul_of_one_le_right p.le (le_add_of_nonneg_right (abs_nonneg _))
    by_cases l : φ x < 7/32
    · rw [(y.low _ l).1,MHD.jet_equal (h.still_germ d.smooth.continuous ht (u _ ht) l B),
        sub_self,abs_zero]
      positivity
    exact high t ht x (lt_of_not_ge fun z => n ⟨le_of_not_gt l,z⟩) B i w hw
  intro t ht x hx
  exact high t ht x (by rw [d.core hx]; norm_num)

theorem jets_limit (ε : ℝ) (p : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ k ∈ Icc (-δ) δ, JetControl D B (P k) (Icc 0 τ) ε :=
  small_interval (jets_close d pL pt s o r e p)

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
