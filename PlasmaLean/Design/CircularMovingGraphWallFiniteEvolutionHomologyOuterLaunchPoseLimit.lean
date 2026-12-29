/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPoseOutgoing

/-! # Second-order rigidity modulo the exact symmetries of a discrete hull -/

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

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Pose

open Triple Symmetry

variable {D : Set Space} {Q : ℝ → Space ≃ₜ Space}
    {x y w n : Space} {t s ε : ℝ} {P B : Frame}
    {C : ℕ → Frame} {r : ℕ → ℝ}


theorem act_zero (h : ∀ x, act B x = 0) : B = 0 := by
  have j : B.2 = 0 := by simpa [act] using h 0
  have e : B.1 = 0 := by
    ext1 x
    have k := h x
    rwa [act,j,add_zero] at k
  exact Prod.ext e j

theorem no_escape
    (k : IsCompact D) (s : DiscreteHull D)
    (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (a : EqOn (acceleration Q 0) 0 D)
    (h : Covered D (Material.velocity Q 0) w)
    (b : ∀ i, Fits D Q w (r i) (C i))
    (u : Tendsto r atTop (𝓝[>] 0)) (l : Tendsto C atTop (𝓝 P))
    (d : Tendsto (fun i => ratio (C i) P) atTop (𝓝 B))
    (q : 0 < ε) (m : ∀ i, ε * r i ^ 2 < ‖C i - P‖) :
    B = 0 := by
  have f := fixed_limit k c e (u.mono_right nhdsWithin_le_nhds) b l
  have i := iso_equiv f.iso
  let J := (Equiv.ofBijective _ i).symm
  have o (x) : act P (J x) = x := (Equiv.ofBijective _ i).apply_symm_apply _
  have p := ratio_outgoing c e b f u l d q m a h J o
  have y (j : ℕ) : C j ≠ P := sub_ne_zero.mp (norm_pos_iff.mp
    ((mul_nonneg q.le (sq_nonneg _)).trans_lt (m j)))
  have α := ratio_limit y (fun j => (b j).iso) f.iso l d
  have β := outgoing_rigid_zero k s (V:=act B ∘ J) (by
    intro x y
    have v := α (J x) (J y)
    rwa [o,o] at v) p
  apply act_zero
  intro x
  have dx := congrFun β (act P x)
  change act B (J (act P x)) = 0 at dx
  have γ : J (act P x) = x := i.1 (o (act P x))
  rwa [γ] at dx

/-- For any choice of instantaneous realizing frame, subtract the
common linear translation. The remainder is within little-o of t²,
in both its matrix and offset, of an exact symmetry. -/
theorem estimate (k : IsCompact D) (s : DiscreteHull D)
    (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (a : EqOn (acceleration Q 0) 0 D)
    (h : Covered D (Material.velocity Q 0) w) (q : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ C, Fits D Q w t C →
      ∃ P, Fixed D P ∧ ‖C-P‖ ≤ ε * t^2 := by
  by_contra z
  have i : ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ C, Fits D Q w t C ∧
      ∀ P, Fixed D P → ε * t^2 < ‖C-P‖ := by
    have q : ∃ᶠ t in 𝓝[>] (0:ℝ), ¬ (∀ C, Fits D Q w t C →
        ∃ P, Fixed D P ∧ ‖C-P‖ ≤ ε * t^2) := not_eventually.mp z
    exact q.mono (fun _ u => by push Not at u; exact u)
  obtain ⟨r,u,l⟩ := frequently_iff_seq_forall.mp i
  choose C b m using l
  obtain ⟨x,g,_⟩ := h 0
  obtain ⟨P,φ,φ₀,j⟩ := compact_frames k ⟨x,g.1⟩ c e (u.mono_right nhdsWithin_le_nhds) b
  have y := u.comp φ₀.tendsto_atTop
  have v := fixed_limit k c e (y.mono_right nhdsWithin_le_nhds) (fun i => b (φ i)) j
  have ν (i : ℕ) : (C ∘ φ) i ≠ P := sub_ne_zero.mp (norm_pos_iff.mp
    ((mul_nonneg q.le (sq_nonneg _)).trans_lt (m (φ i) P v)))
  obtain ⟨B,n,ψ,ψ₀,d⟩ := ratio_subseq ν
  have l := no_escape k s c e a h (fun i => b (φ (ψ i)))
    (y.comp ψ₀.tendsto_atTop) (j.comp ψ₀.tendsto_atTop) d q (fun i => m (φ (ψ i)) P v)
  rw [l,norm_zero] at n
  exact zero_ne_one n

end Pose

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
