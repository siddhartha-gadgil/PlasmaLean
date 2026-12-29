/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationSeparation

/-! # Pointwise motion and relative-density change between every pair of times -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

namespace Interior

variable {P : ℝ → Space ≃ₜ Space} {Ω : Set Space} {B : Space → Space} {a : ℝ} {I' : Set ℝ}

variable {x : Space} {r T : ℝ}

/-- Labels are measured in the reference configuration, density at
their current positions. A single pair of constants controls the entire
ball and all pairs of distinct times. -/
structure RateBounds (P : ℝ → Space ≃ₜ Space) (I : Set ℝ) (x : Space) (r : ℝ) : Prop where
  moving : Material.velocity P 0 x ≠ 0
  compressing : fieldDiv (Material.velocity P 0) x ≠ 0
  speed : ∀ t ∈ I, ∀ y ∈ ball x r,
    ‖Material.velocity P 0 x‖/2 < ‖Material.velocity P t y‖
  travel : ∀ t ∈ I, ∀ s ∈ I, t ≠ s → ∀ y ∈ ball x r,
    |t-s| * (‖Material.velocity P 0 x‖/2) < ‖P t y - P s y‖
  relative : ∀ t ∈ I, ∀ s ∈ I, t ≠ s → ∀ y ∈ ball x r,
    |t-s| * (|fieldDiv (Material.velocity P 0) x|/2) <
      |density (P t) (P t y) - density (P s) (P s y)|

private theorem density_rate_near (c : Regular P) (e : P 0 = Homeomorph.refl _)
    (d : fieldDiv (Material.velocity P 0) x ≠ 0) :
    ∀ᶠ z : (ℝ × ℝ) × Space in 𝓝 ((0,0),x), z.1.1 ≠ z.1.2 →
      |z.1.1-z.1.2| * (|fieldDiv (Material.velocity P 0) x|/2) <
        |density (P z.1.1) (P z.1.1 z.2) - density (P z.1.2) (P z.1.2 z.2)| := by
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
  have h := separation_near ((smooth_J c).contDiffAt.inv q) one_ne_zero u (neg_ne_zero.mpr d)
  simpa only [Real.norm_eq_abs,abs_neg,density,Homeomorph.symm_apply_apply,Pi.inv_apply,
    Function.uncurry_apply_pair,Material.J,Material.F] using h

private theorem travel_near (c : Regular P) (w : Material.velocity P 0 x ≠ 0) :
    ∀ᶠ z : (ℝ × ℝ) × Space in 𝓝 ((0,0),x), z.1.1 ≠ z.1.2 →
      |z.1.1-z.1.2| * (‖Material.velocity P 0 x‖/2) < ‖P z.1.1 z.2 - P z.1.2 z.2‖ :=
  separation_near (Z := fun z => P z.1 z.2) (x := x) (n := 2)
    (ContDiff.contDiffAt c) (by norm_num) (rate_R c 0 x) w

private theorem speed_near (c : Regular P) (w : Material.velocity P 0 x ≠ 0) :
    ∀ᶠ z : (ℝ × ℝ) × Space in 𝓝 ((0,0),x),
      ‖Material.velocity P 0 x‖/2 < ‖Material.velocity P z.1.1 z.2‖ := by
  have v : Continuous (fun z : (ℝ × ℝ) × Space => ‖Material.velocity P z.1.1 z.2‖) :=
    ((smooth_velocity c).continuous.comp
      ((continuous_fst.fst).prodMk continuous_snd)).norm
  apply (v.tendsto ((0,0),x)).eventually
  exact lt_mem_nhds (half_lt_self (norm_pos_iff.mpr w))

/-- An initially moving and compressible label gives uniform travel
and relative-density separation on a positive-radius ball for a common
initial time interval. -/
theorem rate_bounds (c : Regular P) (e : P 0 = Homeomorph.refl _) (op : IsOpen D)
    (hx : x ∈ D) (pt : 0 < T) (w : Material.velocity P 0 x ≠ 0)
    (d : fieldDiv (Material.velocity P 0) x ≠ 0) :
    ∃ τ ∈ Ioc 0 T, ∃ r > 0, ball x r ⊆ D ∧ RateBounds P (Icc 0 τ) x r := by
  have a := speed_near c w
  have m := travel_near c w
  have l := density_rate_near c e d
  obtain ⟨τ,hτ,r,pr,k,bnd⟩ := separation_box pt hx op (a.and (m.and l))
  exact ⟨τ,hτ,r,pr,k,w,d,fun t ht y hy => (bnd t ht t ht y hy).1,
    fun t ht s hs h y hy => (bnd t ht s hs y hy).2.1 h,
    fun t ht s hs h y hy => (bnd t ht s hs y hy).2.2 h⟩

end Interior

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
