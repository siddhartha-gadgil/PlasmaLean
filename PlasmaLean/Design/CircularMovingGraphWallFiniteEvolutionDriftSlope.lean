/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftSweeps
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationRates

/-! # A signed two-time estimate for material density changes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

variable {ε : ℝ}

/-- Strict differentiability controls secants uniformly in the
particle label. The error can be chosen before the neighborhood. -/
theorem slope_near {Z : ℝ × Space → ℝ} {w : ℝ} {n : ℕ∞ω}
    (c : ContDiffAt ℝ n Z (0,x)) (hn : n ≠ 0)
    (d : HasDerivAt (fun t => Z (t,x)) w 0) (p : 0 < ε) :
    ∀ᶠ z : (ℝ × ℝ) × Space in 𝓝 ((0,0),x),
      |Z (z.1.1,z.2)-Z (z.1.2,z.2) - (z.1.1-z.1.2)*w| ≤ ε * |z.1.1-z.1.2| := by
  have f := (c.differentiableAt hn).hasFDerivAt
  have τ : HasDerivAt (fun t : ℝ => (t,x)) (1,0) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ _)
  have u : fderiv ℝ Z (0,x) (1,0) = w := (f.comp_hasDerivAt 0 τ).unique d
  have e := (c.hasStrictFDerivAt f hn).isLittleO.bound p
  let pair := fun z : (ℝ × ℝ) × Space => ((z.1.1,z.2),(z.1.2,z.2))
  have cp : Continuous pair := by unfold pair; fun_prop
  filter_upwards [(cp.tendsto ((0,0),x)).eventually e] with z hz
  obtain ⟨⟨t,s⟩,y⟩ := z
  change ‖Z (t,y) - Z (s,y) - fderiv ℝ Z (0,x) ((t,y)-(s,y))‖ ≤
    ε * ‖(t,y)-(s,y)‖ at hz
  have step : (t,y)-(s,y) = (t-s) • ((1:ℝ),(0:Space)) := by
    ext <;> simp
  rw [step,map_smul,u,norm_smul,Prod.norm_mk,norm_one,norm_zero,max_eq_left zero_le_one,
    mul_one,Real.norm_eq_abs,Real.norm_eq_abs,smul_eq_mul] at hz
  exact hz

theorem density_secants (c : Regular P) (e : P 0 = Homeomorph.refl _)
    (o : IsOpen D) (m : x ∈ D) (pt : 0 < T) (p : 0 < ε) :
    ∃ τ ∈ Ioc 0 T, ∃ r > 0, ball x r ⊆ D ∧
      ∀ t ∈ Icc 0 τ, ∀ s ∈ Icc 0 τ, ∀ y ∈ ball x r,
        |density (P t) (P t y) - density (P s) (P s y) -
          (t-s)*(-fieldDiv (Material.velocity P 0) x)| ≤ ε * |t-s| := by
  have j : Material.J P 0 x = 1 := by
    simp [Material.J,Material.F,e,Homeomorph.refl,ContinuousLinearMap.det]
  have q : Function.uncurry (Material.J P) (0,x) ≠ 0 := by
    change Material.J P 0 x ≠ 0
    rw [j]
    exact one_ne_zero
  have u : HasDerivAt (fun s => (Material.J P s x)⁻¹)
      (-fieldDiv (Material.velocity P 0) x) 0 := by
    have hi := (jac_launch c e x).inv (show Material.J P 0 x ≠ 0 by rw [j]; exact one_ne_zero)
    rw [j,one_pow,div_one] at hi
    exact hi
  have h := slope_near ((smooth_J c).contDiffAt.inv q) one_ne_zero u p
  simpa only [density,Homeomorph.symm_apply_apply,Pi.inv_apply,
    Function.uncurry_apply_pair,Material.J,Material.F] using separation_box pt m o h

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
