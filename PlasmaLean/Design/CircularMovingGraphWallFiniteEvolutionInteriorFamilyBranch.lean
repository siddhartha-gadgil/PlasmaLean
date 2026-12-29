/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyPhysical

/-! # A common moving plasma branch with the launch field held fixed -/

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

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

variable {C τ L : ℝ} {r : 0 < R}

/-- The same time, reference density and background field apply to
every perturbation in the fixed sublevel. -/
structure Branch (Ω : Set Space) (B : Space → Space) (μ p ρ γ : ℝ) (a : Space)
    {R : ℝ} (r : 0 < R) (L T C τ : ℝ) (Z : Velocities a R L → ℝ → Profile Index)
    (P : Velocities a R L → ℝ → Space ≃ₜ Space) : Prop where
  interval : τ ∈ Ioo 0 T
  bound : 0 < C
  solve : ∀ v, Solves (matrix μ p ρ γ (cutoff a r)) (initial a r v.val B) T (Z v)
  jets : ∀ v, UniformJets (Z v) T C
  cell : ∀ v, Cell Ω B (P v) μ p ρ γ (Icc 0 τ)
  start : ∀ v, Material.velocity (P v) 0 = v.val
  inside : ∀ v, ∀ t ∈ Icc 0 τ, EqOn (physical B (P v) t) (Z v t) (ball a (3*R))
  fixed : ∀ v, ∀ t ∈ Icc 0 τ, EqOn (physical B (P v) t)
    (quiet B t) (closedBall a (2*R))ᶜ
  background : ∀ v, v.val = 0 → ∀ t ∈ Icc 0 τ, EqOn (Z v t) (quiet B t) (ball a (3*R))

variable {Z : Velocities a R L → ℝ → Profile Index}
    {P : Velocities a R L → ℝ → Space ≃ₜ Space}

theorem branch (gas : Gas μ p ρ γ) (o : IsOpen Ω) (s : Side Ω B)
    (r : 0 < R) (m : closedBall a (5*R) ⊆ Ω) (pt : 0 < T) (pc : 0 < C)
    (sol : ∀ v, Solves (matrix μ p ρ γ (cutoff a r)) (initial a r v.val B) T (Z v))
    (b : ∀ v, UniformJets (Z v) T C) :
    ∃ τ P, Branch Ω B μ p ρ γ a r L T C τ Z P := by
  obtain ⟨τ,h,w⟩ := window gas o s r m pt pc
  choose P j using fun v => identify gas s r m h v.property.2.1 (sol v)
    (w _ _ (sol v) (b v))
  refine ⟨τ,P,h,pc,sol,b,fun v => (j v).1,fun v => (j v).2.1,
    fun v t ht => ((j v).2.2 t ht).1,fun v t ht => ((j v).2.2 t ht).2,?_⟩
  intro v hv t ht x hx
  exact (w _ _ (sol v) (b v) t ht x hx).2 fun y _ => congrFun hv y

theorem uniform (gas : Gas μ p ρ γ) (o : IsOpen Ω) (s : Side Ω B)
    (r : 0 < R) (m : closedBall a (5*R) ⊆ Ω) (L : ℝ)
    (e : Advance (matrix μ p ρ γ (cutoff a r)) (Hyperbolic.energy (metric μ p ρ γ))) :
    ∃ T C τ Z P, Branch Ω B μ p ρ γ a r L T C τ Z P := by
  have j := matrix_symm gas (cutoff a r).contDiff (cutoff a r).hasCompactSupport
  obtain ⟨T,pt,C,pc,q⟩ := e.local_uniform j.toLocalized (ceiling μ ρ a r B L)
  choose Z h using fun v => q (lift gas o s r m v)
  obtain ⟨τ,P,z⟩ := branch gas o s r m pt pc (Z := Z)
    (fun v => (h v).1) (fun v => (h v).2)
  exact ⟨T,C,τ,Z,P,z⟩

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
