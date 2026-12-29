/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyJetControl

/-! # Uniform additive derivative errors on compact subsets -/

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

/-- Absolute errors for the derivatives of the actual Eulerian
profiles evaluated at corresponding material points. -/
def JetError (n : ℕ) (K : Set Space) (F : Space → Space) (P : ℝ → Space ≃ₜ Space)
    (I : Set ℝ) (ε : ℝ) : Prop :=
  ∀ i, ∀ w ∈ words n, ∀ t ∈ I, ∀ x ∈ K,
    |Limit.jet (MHD.physical F P t) i w (P t x) - Limit.jet (MHD.quiet F t) i w x| < ε

variable {K M : Set Space} {n : ℕ}

theorem additive {I : Set ℝ} (c : IsCompact K) (h : ∀ i, ∀ w ∈ words n,
    ContinuousOn (Limit.jet (MHD.quiet F 0) i w) K)
    (a : ∀ η > (0:ℝ), ∀ᶠ k in 𝓝 (0:ℝ), ∀ t ∈ I, ∀ x ∈ K, ∀ i, ∀ w ∈ words n,
      |Limit.jet (MHD.physical F (P k) t) i w (P k t x) - Limit.jet (MHD.quiet F t) i w x| <
        η * (1 + |Limit.jet (MHD.quiet F t) i w x|)) (p : 0 < ε) :
    ∀ᶠ k in 𝓝 (0:ℝ), JetError n K F (P k) I ε := by
  unfold JetError
  apply eventually_all.mpr
  intro i
  apply (eventually_all_finset _).mpr
  intro w hw
  obtain ⟨C,b⟩ := c.exists_bound_of_continuousOn (h i w hw)
  have y : 0 < 1+|C| := by positivity
  have q := div_pos p y
  filter_upwards [a _ q] with k hk t ht x hx
  have m : |Limit.jet (MHD.quiet F t) i w x| ≤ |C| := (b x hx).trans (le_abs_self _)
  exact (hk t ht x hx i w hw).trans_le ((mul_le_mul_of_nonneg_left
    (add_le_add_right m 1) q.le).trans_eq (div_mul_cancel₀ _ y.ne'))

theorem interior_continuous (o : IsOpen D) (s : Side D B) (m : K ⊆ D)
    (i : MHD.Index) (w : Limit.Word) :
    ContinuousOn (Limit.jet (MHD.quiet B 0) i w) K := by
  intro x hx
  have b : ContDiffAt ℝ ∞ (MHD.quiet B 0) x :=
    MHD.launch_regular contDiffAt_const (MHD.side_analytic o s (m hx)).contDiffAt
  exact (Drift.jet_smooth b i w).continuousAt.continuousWithinAt

theorem jets_additive (d : Drift.Cut φ D E) (pL : 0 < L) (pt : 0 < τ)
    (s : Side (E \ closure D) B) (o : IsOpen E)
    (r : ∀ k ∈ Icc (-L) L, Run φ k (Icc 0 τ) B (P k) (Z k))
    (e : EquilibriumLimit φ B Z τ) (n4 : n ≤ 4) (k : IsCompact K) (m : IsCompact M)
    (sub : K ⊆ closure D)
    (f : ∀ i, ∀ w ∈ words n, ContinuousOn (Limit.jet (MHD.quiet F 0) i w) K)
    (g : ∀ i, ∀ w ∈ words n, ContinuousOn (Limit.jet (MHD.quiet B 0) i w) M) (p : 0 < ε) :
    ∀ᶠ c in 𝓝 (0:ℝ),
      JetError n K F (P c) (Icc 0 τ) ε ∧ JetError n M B (P c) (Icc 0 τ) ε := by
  have h : words n ⊆ words 4 := fun _ w => mem_words.mpr ((mem_words.mp w).trans n4)
  refine (additive k f ?_ p).and (additive m g ?_ p)
  · intro η pη
    filter_upwards [jets_close d pL pt s o r e pη] with c hc t ht x hx i w hw
    exact hc.core t ht x (sub hx) F i w (h hw)
  intro η pη
  filter_upwards [jets_close d pL pt s o r e pη] with c hc t ht x _ i w hw
  exact hc.shell t ht x i w (h hw)

theorem jets_compact (d : Drift.Cut φ D E) (pL : 0 < L) (pt : 0 < τ)
    (s : Side (E \ closure D) B) (o : IsOpen E)
    (r : ∀ k ∈ Icc (-L) L, Run φ k (Icc 0 τ) B (P k) (Z k))
    (e : EquilibriumLimit φ B Z τ) (f : Side D F) (u : IsOpen D)
    (k : IsCompact K) (m : IsCompact M) (j : K ⊆ D) (l : M ⊆ E \ closure D) (p : 0 < ε) :
    ∀ᶠ c in 𝓝 (0:ℝ),
      JetError 4 K F (P c) (Icc 0 τ) ε ∧ JetError 4 M B (P c) (Icc 0 τ) ε :=
  jets_additive d pL pt s o r e le_rfl k m (j.trans subset_closure)
    (fun i w _ => interior_continuous u f j i w)
    (fun i w _ => interior_continuous (o.sdiff isClosed_closure) s l i w) p

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
