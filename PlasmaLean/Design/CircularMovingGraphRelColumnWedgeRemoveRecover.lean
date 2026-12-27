/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveCompact

/-! # Recovery of the unpunctured spacetime multiplier on occupied momenta -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {B : ℝ} {ψ : ℝ × Space → ℝ} {m g j φ : Domain → ℝ} {z : Domain}

/-- The derivative falling on the spacetime multiplier yields the transport
of density and flux. The angular action falls entirely on the weight. -/
def reduced (V : Domain → Point) (ν : ℝ → ℝ) (m g j : Domain → ℝ)
    (ψ : ℝ × Space → ℝ) (φ : Domain → ℝ) (z : Domain) :=
  m z * (ψ (location z) * action V (diffusive ν) φ z +
    φ z * fderiv ℝ ψ (location z) (1,(V z).1)) +
    g z * (ψ (location z)*φ z) + j z * (|ψ (location z)| * ‖grad φ z‖)

theorem stage_outer (V : Domain → Point) (ν : ℝ → ℝ) (m g j : Domain → ℝ)
    (l : 0 < B) (d : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ)
    (u : ‖z.2.2‖ < B) (p : DifferentiableAt ℝ φ z) :
    stage V (diffusive ν) m g j (outer B ψ * φ) z = reduced V ν m g j ψ φ z := by
  have o := outer_test l d k
  rw [stage,o.action_mul V ν p,o.grad_mul p,outer_grad l d u,smul_zero,add_zero,
    norm_smul,Real.norm_eq_abs,Pi.mul_apply,outer_eq l ψ u.le,outer_derivative l d u]
  rfl

theorem stage_unweighted (V : Domain → Point) (ν : ℝ → ℝ) (m g j : Domain → ℝ)
    (l : 0 < B) (d : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ)
    (u : ‖z.2.2‖ < B) :
    stage V (diffusive ν) m g j (outer B ψ) z =
      m z * fderiv ℝ ψ (location z) (1,(V z).1) + g z * ψ (location z) := by
  have o := outer_test l d k
  rw [stage,o.action_base,outer_grad l d u,norm_zero,mul_zero,add_zero,
    outer_eq l ψ u.le,outer_derivative l d u]
  rfl

theorem outside (V : Domain → Point) (ν : ℝ → ℝ) (ψ : ℝ × Space → ℝ)
    (φ : Domain → ℝ) (z : Domain) (h : m z = 0 ∧ g z = 0 ∧ j z = 0) (B : ℝ) :
    stage V (diffusive ν) m g j (outer B ψ * φ) z = reduced V ν m g j ψ φ z := by
  simp [stage,reduced,h.1,h.2.1,h.2.2]

variable {T : ℝ} {K : Set Space} {V : Domain → Point} {ν : ℝ → ℝ}

/-- There is no approximation error from the outer compactification as
soon as the coefficients vanish beyond its plateau. -/
theorem recover (l : 0 < B) (d : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ)
    (p : ∀ᵐ z ∂region T K, DifferentiableAt ℝ φ z)
    (u : ∀ᵐ z ∂region T K, B ≤ ‖z.2.2‖ → m z = 0 ∧ g z = 0 ∧ j z = 0)
    (a : Data T K V (diffusive ν) m g j (outer B ψ * φ)) :
    Integrable (reduced V ν m g j ψ φ) (region T K) ∧
    Tendsto (fun b => iterated T K (stage V (diffusive ν) m g j (mask b (outer B ψ * φ))))
      (𝓝[>] 0) (𝓝 (iterated T K (reduced V ν m g j ψ φ))) := by
  have e : stage V (diffusive ν) m g j (outer B ψ * φ) =ᵐ[region T K]
      reduced V ν m g j ψ φ := by
    filter_upwards [p,u] with z c w
    rcases lt_or_ge ‖z.2.2‖ B with v|v
    · exact stage_outer V ν m g j l d k v c
    · exact outside V ν ψ φ z (w v) B
  have i := a.integrable.congr e
  refine ⟨i,?_⟩
  rw [iterated_eq i,← integral_congr_ae e,← iterated_eq a.integrable]
  exact a.iterated_limit

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
