/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchDivergence

/-! # Neither a translating nor a homothetic outer collar can be launched -/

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


variable (pm : 0 ≤ μ) (pq : q ≤ p) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
include u pm pq p₀ w hn z n

/-- Matching pressure rates rule out every nonzero initial affine normal
motion. There is no restriction on the tangential velocity or subsequent
shape. -/
theorem rigid_rate (h : Normal Ψ o m.shell (Outer.Affine.change d))
    (e : ∀ x ∈ range (Forms.torusMap v.S v.w),
      pressureRate v.G (Material.velocity m.shell 0) (Outer.Affine.change d) (μ*q) γ x =
        -2*d.1*‖v.G x‖^2 - 3*d.1*(μ*q)*γ) : d = 0 := by
  by_contra a
  obtain ⟨y,f⟩ := defect_positive u pm pq w hn z n h a p₀
  dsimp only at f
  rw [defect,e _ (mem_range_self y),sub_self,zero_mul] at f
  exact lt_irrefl _ f

/-- Equality of the initial normal and tangential velocities to an
affine field on the sheet, together with just the scalar divergence
of that field, is already incompatible with a nonzero launch. -/
theorem rigid_jet (h : EqOn (Material.velocity m.shell 0) (Outer.Affine.change d)
    (range (Forms.torusMap v.S v.w)))
    (e : ∀ x ∈ range (Forms.torusMap v.S v.w),
      fieldDiv (Material.velocity m.shell 0) x = 3*d.1) : d = 0 := by
  by_contra a
  obtain ⟨y,f⟩ := transverse_positive u pm pq w hn z n h a p₀
  dsimp only at f
  rw [e _ (mem_range_self y),sub_self,zero_mul] at f
  exact lt_irrefl _ f

/-- It suffices to prescribe the launch velocity on the material side
of an arbitrarily narrow outer collar. -/
theorem rigid_collar (k : IsOpen Ω) (b : frontier (core v.S v.w) ⊆ Ω)
    (e : EqOn (Material.velocity m.shell 0) (Outer.Affine.change d)
      (Ω ∩ (core v.S v.w \ core v.R v.z))) : d = 0 := by
  have c : ContDiff ℝ 1 (Material.velocity m.shell 0) :=
    (smooth_velocity w.motion.shell).comp (contDiff_const.prodMk contDiff_id)
  have i := (Outer.Affine.smooth d).of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)
  let S := (Ω ∩ (closure (core v.R v.z))ᶜ) ∩ core v.S v.w
  have o₁ : IsOpen S := (k.inter isClosed_closure.isOpen_compl).inter v.dom.oo
  have l : EqOn (Material.velocity m.shell 0) (Outer.Affine.change d) S :=
    fun _ y => e ⟨y.1.1,y.2,fun j => y.1.2 (subset_closure j)⟩
  have f : EqOn (fderiv ℝ (Material.velocity m.shell 0)) (fderiv ℝ (Outer.Affine.change d)) S :=
    fun _ j => (l.eventuallyEq_of_mem (o₁.mem_nhds j)).fderiv_eq
  have a : range (Forms.torusMap v.S v.w) ⊆ closure S := by
    intro x hx
    have g := (Faces.last u).subset hx
    exact (k.inter isClosed_closure.isOpen_compl).inter_closure
      ⟨⟨b g,fun j => pathComponentIn_subset (v.nested j) hx⟩,frontier_subset_closure g⟩
  apply rigid_jet u pm pq p₀ w hn z n ((l.closure c.continuous i.continuous).mono a)
  intro x hx
  rw [← affine_div d x]
  exact congrArg divOp (f.closure (c.continuous_fderiv one_ne_zero)
    (i.continuous_fderiv one_ne_zero) (a hx))

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
