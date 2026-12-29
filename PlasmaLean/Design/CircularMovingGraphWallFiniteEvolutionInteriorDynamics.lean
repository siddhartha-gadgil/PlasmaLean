/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorClassical

/-! # Eulerian compressible ideal MHD on an open patch -/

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

namespace Interior

variable {Ω K D : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

variable {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

/-- Directional derivative along the Eulerian fluid velocity, with
time as the first coordinate of spacetime. -/
def advect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : ℝ → Space → Space) (Z : ℝ → Space → E) (t : ℝ) (x : Space) :=
  fderiv ℝ (Function.uncurry Z) (t,x) (1,U t x)

/-- N is the density relative to the constant reference density ρ.
Both pressure and inertial force are expressed in magnetic units. -/
structure System (Ω : Set Space) (I : Set ℝ) (B : Space → Space) (μ p ρ γ : ℝ)
    (N : ℝ → Space → ℝ) (U G : ℝ → Space → Space) : Prop where
  initial : ∀ x ∈ Ω, N 0 x = 1 ∧ G 0 x = B x
  dn : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (Function.uncurry N) (t,x)
  du : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (Function.uncurry U) (t,x)
  dg : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (Function.uncurry G) (t,x)
  pressure : ∀ t ∈ I, ContDiffOn ℝ 1 (fun x => μ*p*(N t x)^γ) Ω
  flux : ∀ t ∈ I, ContDiffOn ℝ 1 (G t) Ω
  div : ∀ t ∈ I, ∀ x ∈ Ω, fieldDiv (G t) x = 0
  mass : ∀ t ∈ I, ∀ x ∈ Ω, advect U N t x = -N t x * fieldDiv (U t) x
  induction : ∀ t ∈ I, ∀ x ∈ Ω,
    advect U G t x = fderiv ℝ (U t) x (G t x) - fieldDiv (U t) x • G t x
  momentum : ∀ t ∈ I, ∀ x ∈ Ω,
    force (G t) (fun y => μ*p*(N t y)^γ) x = (μ*ρ*N t x) • advect U U t x

/-- Material trajectories solve the particle ODE on the patch. -/
def Follows (Ω : Set Space) (I : Set ℝ) (P : ℝ → Space ≃ₜ Space) (U : ℝ → Space → Space) :=
  ∀ t ∈ I, ∀ x ∈ Ω, Material.velocity P t x = U t (P t x)

theorem Patch.mem (h : Patch Ω K P I) (ht : t ∈ I) (hx : x ∈ Ω) : P t x ∈ Ω := by
  exact (h.image ht h.sub) ▸ mem_image_of_mem _ hx

theorem Patch.mem_symm (h : Patch Ω K P I) (ht : t ∈ I) (hx : x ∈ Ω) :
    (P t).symm x ∈ Ω := by
  have a := h.image ht h.sub
  rw [(P t).image_eq_preimage_symm] at a
  exact a.ge hx

theorem Follows.spatial (f : Follows Ω I P U) (h : Patch Ω K P I) (ht : t ∈ I) :
    EqOn (spatialVelocity P t) (U t) Ω := by
  intro y hy
  simpa [spatialVelocity] using f t ht ((P t).symm y) (h.mem_symm ht hy)

theorem Follows.path_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : ℝ → Space → E} (f : Follows Ω I P U) (h : Patch Ω K P I) (ht : t ∈ I)
    (hx : x ∈ Ω) (a : DifferentiableAt ℝ (Function.uncurry Z) (t,P t x)) :
    HasDerivAt (fun s => Z s (P s x)) (advect U Z t (P t x)) t := by
  have v := rate_R h.regular t x
  rw [f t ht x hx] at v
  exact a.hasFDerivAt.comp_hasDerivAt t (l := Function.uncurry Z)
    ((hasDerivAt_id' t).prodMk v)

theorem Follows.jac_rate (f : Follows Ω I P U) (h : Patch Ω K P I) (ht : t ∈ I)
    (hx : x ∈ Ω) :
    HasDerivAt (fun s => J P s x) (J P t x * fieldDiv (U t) (P t x)) t := by
  have e : spatialVelocity P t =ᶠ[𝓝 (P t x)] U t :=
    (f.spatial h ht).eventuallyEq_of_mem (h.op.mem_nhds (h.mem ht hx))
  have r := rate_J h.regular t x
  rw [Jdot_div h.regular (h.positive ht x),fieldDiv,e.fderiv_eq] at r
  exact r

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
