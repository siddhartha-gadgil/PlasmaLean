/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSpinStrain

/-! # No normal launch by translation, rigid rotation or dilation of the outer collar -/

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
variable {A₀ B₀ : Matrix} {k : ℝ} {c : Space}
variable {d : ℝ × Space}


namespace Similar

variable (a : Similar A₀ k) (pm : 0 ≤ μ) (pq : q ≤ p) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
include u a pm pq p₀ w hn z n

/-- Even arbitrary tangential slip is permitted provided the measured
pressure mismatch has the indicated sign against the normal motion. -/
theorem rigid_pressure (h : Normal Ψ o m.shell (spin A₀ c))
    (l : ∀ y, mismatch v.G (Material.velocity m.shell 0) A₀ c k (μ*q) γ (movedPoint Ψ o y) *
      trace Ψ o (spin A₀ c) y ≤ 0) :
    trace Ψ o (spin A₀ c) = 0 ∧ k = 0 := by
  suffices e : trace Ψ o (spin A₀ c) = 0 from ⟨e,spin_zero u a e⟩
  by_contra e
  have g := zero_le_one.trans w.adiabatic.le
  have b := budget_pos u.reg (spin_smooth _ _).continuous e
  have r : 0 < budget Ψ o (spin A₀ c) + 9*k^2*(μ*q)*γ*volume.real (core v.S v.w) :=
    add_pos_of_pos_of_nonneg b (by positivity)
  apply (r.trans_le (spin_excess u a pm pq w hn z n h)).not_ge
  apply integral_nonpos
  intro y
  dsimp only [areaRate]
  rw [mul_left_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (u.reg.area_pos o y).le (l y)

theorem rigid_strain (e : EqOn (Material.velocity m.shell 0) (spin A₀ c)
      (range (Forms.torusMap v.S v.w)))
    (l : ∀ y, let x := movedPoint Ψ o y
              let N := movedNormal Ψ o y
              (⟪fderiv ℝ (Material.velocity m.shell 0) x N,N⟫-k)*trace Ψ o (spin A₀ c) y ≤ 0) :
    trace Ψ o (spin A₀ c) = 0 ∧ k = 0 := by
  have b : ContDiff ℝ 1 (Material.velocity m.shell 0) :=
    (smooth_velocity w.motion.shell).comp (contDiff_const.prodMk contDiff_id)
  apply rigid_pressure u a pm pq p₀ w hn z n
  · intro y
    dsimp only
    rw [u.last,e (mem_range_self y),sub_self,inner_zero_left]
  intro y
  rw [strain_eq u a b e,mul_assoc]
  have g := zero_le_one.trans w.adiabatic.le
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (l y)

theorem rigid_div (e : EqOn (Material.velocity m.shell 0) (spin A₀ c)
      (range (Forms.torusMap v.S v.w)))
    (d : ∀ x ∈ range (Forms.torusMap v.S v.w), fieldDiv (Material.velocity m.shell 0) x = 3*k) :
    trace Ψ o (spin A₀ c) = 0 ∧ k = 0 := by
  have b : ContDiff ℝ 1 (Material.velocity m.shell 0) :=
    (smooth_velocity w.motion.shell).comp (contDiff_const.prodMk contDiff_id)
  apply rigid_strain u a pm pq p₀ w hn z n e
  intro y
  have q := normal_entry u b ((spin_smooth _ _).of_le (by norm_num)) e y
  dsimp only at q ⊢
  rw [a.spin_div,d _ (mem_range_self y),spin_gradient,a _,u.reg.normal_unit,
    one_pow,mul_one,← u.last,sub_self] at q
  rw [← q,zero_mul]

/-- A Euclidean rigid motion or dilation prescribed at launch on even
a thin material-side collar can only be a tangential rigid motion.
The later sheet may evolve arbitrarily. -/
theorem rigid_collar (j : IsOpen Ω) (b : frontier (core v.S v.w) ⊆ Ω)
    (e : EqOn (Material.velocity m.shell 0) (spin A₀ c)
      (Ω ∩ (core v.S v.w \ core v.R v.z))) :
    trace Ψ o (spin A₀ c) = 0 ∧ k = 0 := by
  have f : ContDiff ℝ 1 (Material.velocity m.shell 0) :=
    (smooth_velocity w.motion.shell).comp (contDiff_const.prodMk contDiff_id)
  have i := (spin_smooth A₀ c).of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)
  let S := (Ω ∩ (closure (core v.R v.z))ᶜ) ∩ core v.S v.w
  have o₁ : IsOpen S := (j.inter isClosed_closure.isOpen_compl).inter v.dom.oo
  have l : EqOn (Material.velocity m.shell 0) (spin A₀ c) S :=
    fun _ y => e ⟨y.1.1,y.2,fun r => y.1.2 (subset_closure r)⟩
  have d : EqOn (fderiv ℝ (Material.velocity m.shell 0)) (fderiv ℝ (spin A₀ c)) S :=
    fun _ r => (l.eventuallyEq_of_mem (o₁.mem_nhds r)).fderiv_eq
  have h : range (Forms.torusMap v.S v.w) ⊆ closure S := by
    intro x hx
    have g := (Faces.last u).subset hx
    exact (j.inter isClosed_closure.isOpen_compl).inter_closure
      ⟨⟨b g,fun r => pathComponentIn_subset (v.nested r) hx⟩,frontier_subset_closure g⟩
  apply rigid_div u a pm pq p₀ w hn z n ((l.closure f.continuous i.continuous).mono h)
  intro x hx
  rw [← a.spin_div c x]
  exact congrArg divOp (d.closure (f.continuous_fderiv one_ne_zero)
    (i.continuous_fderiv one_ne_zero) (h hx))

end Similar

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
