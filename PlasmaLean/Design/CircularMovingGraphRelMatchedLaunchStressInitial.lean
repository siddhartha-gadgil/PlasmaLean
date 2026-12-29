/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressVessel

/-! # A matched kinetic launch on the prescribed finite winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel Average InnerProductSpace
open Fields.QSRank Vacuum RelBackground
open Mild.Pulse.Spatial
open PhaseData Forms Contract PolynomialField Design.RationalStellarator
namespace LaunchStress
open Mollifier Mollifier.Residual
variable {τ β : ℝ} {v : Device τ β} {r w L M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
variable {P : Profiles J} {x : Space}
variable {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K D : ℝ}

/-- Launch conclusions stated directly for a phase density and the
smoothed field. Coordinates are x, the reference point is L⁻¹ • x.
All bounds are pointwise for this smooth representative. The associated
kinetic datum also carries the a.e. Maxwell observations. -/
structure Initial (v : Device τ β) (z : Zone a c N) (W : Set Space)
    (q w L Rₘ C D M : ℝ) (F : Flight.Species.Phase → ℝ) : Prop where
  length : 0 < L
  width : 0 < w
  smooth : ∀ i, ContDiff ℝ ∞ (fun y : Space × Space => F (y.1,i,y.2))
  compact : HasCompactSupport F
  support : ∀ p, F p ≠ 0 → p.1 ∈ gas v w L ∧ ‖p.2.2‖ ≤ Rₘ
  contained : closure (gas v w L) ⊆ expand L v.W
  cap : ∀ p, F p ∈ Icc (0:ℝ) C
  total : ∃ g : Flight.Species.Total, (∀ᵐ p ∂Flight.Species.ν, g p = F p) ∧
    ∀ᵐ x, (∫ y, g (x,y) * charges q y.1 ∂Flight.Species.μ) = 0 ∧
      Flight.Species.current masses (charges q) masses_pos g x =
        electric (fieldCurl (Traces.physical v w L) x)
  field : ContDiff ℝ ∞ (Traces.physical v w L)
  div : ∀ x, fieldDiv (Traces.physical v w L) x = 0
  total_field : ∀ x ∈ expand L (closure v.W),
    ContDiffAt ℝ 1 (magnetic v w L) x ∧ fieldDiv (magnetic v w L) x = 0 ∧
    fieldCurl (magnetic v w L) x = fieldCurl (Traces.physical v w L) x
  charge : ∀ x, particleCharge q (fun y => F (x,y)) = 0
  momentum : ∀ x, particleMomentum (fun y => F (x,y)) = 0
  current : ∀ x, particleCurrent q (fun y => F (x,y)) = fieldCurl (Traces.physical v w L) x
  balanced : ∀ x ∈ expand L (closure v.W), ∀ e,
    fieldDiv (totalRow F (magnetic v w L) e) x = 0
  lower : ∀ x, 43.2 * fraction w (expand L (outsideRegion v)) x ≤
    particleTrace (fun y => F (x,y))
  positive : ∀ x, x ∈ gas v w L ↔ 0 < particleTrace (fun y => F (x,y))
  anisotropic : ∀ x e,
    let f := fun y => F (x,y)
    ‖particleRow f e - (particleTrace f/3) • e‖ ≤ 2 * (M * (w/L)) * particleTrace f * ‖e‖
  off : ∀ x ∉ thickening w (expand L (faces v)),
    magnetic v w L x = v.v.field v.H (L⁻¹ • x) ∧
    particleCurrent q (fun y => F (x,y)) = 0 ∧
    ∀ y, |F (x,y) - distribution z (step v (L⁻¹ • x)) y| ≤ D*(w/L)
  exact_off : ∀ x ∉ expand L W, ∀ y, F (x,y) = distribution z (step v (L⁻¹ • x)) y
  protected_core : Protected v (w/L)
  transform : ∀ μ φ ψ : ℝ, 0 < μ → EmbeddedCurrentFreeTransform μ (magnetic v w L)
    {⟨L • v.pair.R,L • v.pair.z,v.u₁.ι,φ⟩,⟨L • v.pair.S,L • v.pair.w,v.u₂.ι,ψ⟩} 0 (1/3)

end LaunchStress

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
