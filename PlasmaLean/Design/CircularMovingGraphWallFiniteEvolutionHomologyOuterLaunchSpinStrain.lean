/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSpinLaw

/-! # The signed strain condition for arbitrary similarities, including rotations -/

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


theorem trace_periodic (Ψ : Space ≃ₜ Space) (o : CurvedFace) (V : Space → Space) :
    Periodic (trace Ψ o V) := by
  have e {p q : Plane} (j : o.toTestFace.map p = o.toTestFace.map q) :
      trace Ψ o V p = trace Ψ o V q := by
    rw [trace,trace,movedNormal_descends Ψ o _ _ j,movedPoint,movedPoint,j]
  constructor
  · intro x y
    exact e (by simpa using! o.emb.periodicTorus.torusMap_add_θ (x,y))
  intro x y
  exact e (by simpa using! o.emb.periodicTorus.torusMap_add_φ (x,y))

theorem budget_pos (a : RegularMove Ψ) (g : Continuous V) (j : trace Ψ o V ≠ 0) :
    0 < budget Ψ o V :=
  lt_of_le_of_ne (positive_budget _ _ _) fun e =>
    j (weightedRow_definite o (trace_cont a o g) (trace_periodic _ _ _) e.symm)

namespace Similar

variable (a : Similar A₀ k)
include u a

theorem spin_zero (e : trace Ψ o (spin A₀ c) = 0) : k = 0 := by
  have z : areaRate Ψ o (spin A₀ c) = 0 := by
    ext1 y
    change movedArea Ψ o y * trace Ψ o (spin A₀ c) y = 0
    rw [e,Pi.zero_apply,mul_zero]
  have r := net u a c
  simp only [Outer.Affine.flux_rate u.reg,z,Pi.zero_apply,integral_zero,eq_neg_iff_add_eq_zero,
    zero_add] at r
  exact (mul_eq_zero.mp ((mul_eq_zero.mp r).resolve_left (enclosed_pos u).ne')).resolve_left
    (by norm_num)

theorem strain_eq (b : ContDiff ℝ 1 X)
    (e : EqOn X (spin A₀ c) (range (Forms.torusMap v.S v.w))) (y : Plane) (p γ : ℝ) :
    let x := movedPoint Ψ o y
    let n := movedNormal Ψ o y
    mismatch v.G X A₀ c k p γ x = (‖v.G x‖^2 + p*γ)*(⟪fderiv ℝ X x n,n⟫-k) := by
  have h : ContDiff ℝ 1 (spin A₀ c) := (spin_smooth _ _).of_le (by norm_num)
  have q := normal_entry u b h e y
  dsimp only at q ⊢
  rw [a.spin_div,spin_gradient,a _,u.reg.normal_unit,one_pow,mul_one,← u.last] at q
  rw [mismatch,pressure_shift u b h e (spin A₀ c) _ _ y,a.spin_div,q,
    pressureRate,spin_gradient,sub_self,map_zero,add_zero,real_inner_comm (A₀ _),
    a _,a.spin_div]
  ring

variable (pm : 0 ≤ μ) (pq : q ≤ p) (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
include pm pq w hn z n

theorem spin_excess (h : Normal Ψ o m.shell (spin A₀ c)) :
    budget Ψ o (spin A₀ c) + 9*k^2*(μ*q)*γ*volume.real (core v.S v.w) ≤
      ∫ y, mismatch v.G (Material.velocity m.shell 0) A₀ c k (μ*q) γ (movedPoint Ψ o y) *
        areaRate Ψ o (spin A₀ c) y ∂cellMeasure := by
  have b : ContDiff ℝ 1 (Material.velocity m.shell 0) :=
    (smooth_velocity w.motion.shell).comp (contDiff_const.prodMk contDiff_id)
  rw [← spin_response u a b]
  exact add_le_add_left (necessary u pm pq w hn z n (spin_smooth _ _) h) _

theorem spin_strain (e : EqOn (Material.velocity m.shell 0) (spin A₀ c)
      (range (Forms.torusMap v.S v.w))) :
    budget Ψ o (spin A₀ c) + 9*k^2*(μ*q)*γ*volume.real (core v.S v.w) ≤
      ∫ y, let x := movedPoint Ψ o y
           let n := movedNormal Ψ o y
           (‖v.G x‖^2+μ*q*γ)*(⟪fderiv ℝ (Material.velocity m.shell 0) x n,n⟫-k) *
             areaRate Ψ o (spin A₀ c) y ∂cellMeasure := by
  have b : ContDiff ℝ 1 (Material.velocity m.shell 0) :=
    (smooth_velocity w.motion.shell).comp (contDiff_const.prodMk contDiff_id)
  have h : Normal Ψ o m.shell (spin A₀ c) := by
    intro y
    dsimp only
    rw [u.last,e (mem_range_self y),sub_self,inner_zero_left]
  refine (spin_excess u a pm pq w hn z n h).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [strain_eq u a b e]

end Similar

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
