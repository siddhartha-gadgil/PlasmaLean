/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchInstant

/-! # Localization of nonextendible launch data to any outer tube -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


include u

/-- The same cutoff works for every translation and dilation and may be
localized to any prescribed neighborhood of the outer sheet. -/
theorem local_cut (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω) :
    ∃ D φ, IsOpen D ∧ frontier (core v.S v.w) ⊆ D ∧
      Drift.Cut φ D (Ω ∩ W ∩ (closure (core v.R v.z))ᶜ) := by
  have b : IsCompact (frontier (core v.S v.w)) :=
    v.dom.co.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have r := (a.inter u.wall.op).inter (isClosed_closure (s:=core v.R v.z)).isOpen_compl
  have g : frontier (core v.S v.w) ⊆ Ω ∩ W ∩ (closure (core v.R v.z))ᶜ :=
    fun _ j => ⟨⟨h j,u.gap (frontier_subset_closure j)⟩,
      fun k => j.2 (v.dom.oo.interior_eq.symm ▸ v.nested k)⟩
  obtain ⟨D,o,l,e,k⟩ := exists_open_between_and_isCompact_closure b r g
  obtain ⟨φ,y⟩ := Drift.exists_cut k r e
  exact ⟨D,φ,o,l,y⟩

/-- A formal obstruction to well-posedness for arbitrary launches
subject only to the instantaneous equations. The obstructed data
vanish around the inner interface and the fixed wall. -/
theorem local_family (pm : 0 ≤ μ) (pq : q ≤ p) (p₀ : 0 ≤ q)
    (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω) :
    ∃ D φ, IsOpen D ∧ frontier (core v.S v.w) ⊆ D ∧
      Drift.Cut φ D (Ω ∩ W ∩ (closure (core v.R v.z))ᶜ) ∧
      ∃ M > (0:ℝ), ∀ d : ℝ × Space, d ≠ 0 →
        let V := Outer.Affine.lift φ d
        ContDiff ℝ ∞ V ∧ Size V (M * ‖d‖) ∧
        EqOn V (Outer.Affine.change d) D ∧
        (∃ R, MotionOn v W (Drift.paths R) univ ∧
          Solution v H W μ p q ρ σ γ (Drift.paths R) {0} ∧
          (∀ᶠ t in 𝓝 (0:ℝ), ∀ x, R t x = x + t • V x) ∧
          Material.velocity R 0 = V ∧ Material.acceleration R 0 = 0) ∧
        (∀ (m : Paths) (I : Set ℝ), IsPreconnected I → 0 ∈ I → I.Nontrivial →
          Solution v H W μ p q ρ σ γ m I →
          ¬ EqOn (Material.velocity m.shell 0) V (D ∩ (core v.S v.w \ core v.R v.z))) := by
  obtain ⟨D,φ,k,l,b⟩ := local_cut u a h
  obtain ⟨M,p,s⟩ := Outer.Affine.lift_bound b
  refine ⟨D,φ,k,l,b,M,p,?_⟩
  intro d nd
  have e : EqOn (Outer.Affine.lift φ d) (Outer.Affine.change d) D := by
    intro x j
    rw [Outer.Affine.lift,Pi.smul_apply',b.core (subset_closure j),Pi.one_apply,one_smul]
  have g : ContDiff ℝ ∞ (Outer.Affine.change d) :=
    (contDiff_id.const_smul _).add contDiff_const
  have f := b.smooth.smul g
  refine ⟨f,s _,e,unrestricted u pr ps pg (f.of_le (by norm_num)) b.compact.smul_right ?_,?_⟩
  · exact (tsupport_smul_subset_left φ _).trans fun _ r => (b.shell r).1.2
  intro m I hn z n w r
  exact nd (rigid_collar u pm pq p₀ w hn z n k l (r.trans (e.mono inter_subset_left)))

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
