/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkRealize

/-! # Initial acceleration is forced in both open plasma regions -/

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
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}


theorem weak_zero (o : IsOpen Ω) (inc : Ω ⊆ D) (c : Continuous V)
    (w : ∀ X : Space → Space, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ Ω →
      (∫ x in D, ⟪X x,V x⟫) = 0) : EqOn V 0 (closure Ω) := by
  suffices EqOn V 0 Ω from this.closure c continuous_const
  intro x hx
  have a : Continuous (fun y => ⟪V x,V y⟫) := continuous_const.inner c
  have z : ∀ᵐ y ∂volume, y ∈ Ω → ⟪V x,V y⟫ = 0 := by
    apply o.ae_eq_zero_of_integral_contDiff_smul_eq_zero (a.locallyIntegrable.locallyIntegrableOn Ω)
    intro φ d h j
    have d₁ := d.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have r := w (φ • fun _ => V x) (d₁.smul contDiff_const) h.smul_right
      ((tsupport_smul_subset_left φ _).trans j)
    simp only [Pi.smul_apply',real_inner_smul_left] at r
    simp only [smul_eq_mul]
    rw [← r]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=D) (f:=fun y => φ y * ⟪V x,V y⟫)
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport φ from
        fun g => hy (inc (j g))),zero_mul])).symm
  have e : (fun y => ⟪V x,V y⟫) =ᵐ[volume.restrict Ω] 0 :=
    (ae_restrict_iff' o.measurableSet).mpr z
  exact inner_self_eq_zero.mp (Measure.eqOn_open_of_ae_eq e o a.continuousOn
    continuousOn_const hx)

theorem launch_work {B : Space → Space} (z : R 0 = Homeomorph.refl _)
    (X : Space → Space) (μ p ρ γ : ℝ) :
    spatialWork B R μ p ρ γ 0 X =
      fun x => first X B (μ*p) x + μ * ρ * ⟪X x,acceleration R 0 x⟫ := by
  funext x
  rw [spatialWork,z,spatialAcceleration,z]
  have h : pushField (Homeomorph.refl Space) B = B := by
    funext y
    simp [pushField,ContinuousLinearMap.det]
  simp [density,h,ContinuousLinearMap.det]

theorem acceleration_of_weak {B : Space → Space} (o : IsOpen Ω) (inc : Ω ⊆ D)
    (e : Side D B) (c : Regular R) (z : R 0 = Homeomorph.refl _) (m : μ * ρ ≠ 0)
    (w : ∀ X : Space → Space, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ Ω →
      (∫ x in D, spatialWork B R μ p ρ γ 0 X x) = 0) :
    EqOn (acceleration R 0) 0 (closure Ω) := by
  have r : Continuous (acceleration R 0) :=
    (continuous_acceleration c).comp (continuous_const.prodMk continuous_id)
  apply weak_zero o inc r
  intro X d h j
  have i := Material.first_integrable e.cp e.md (side_mem e) (continuousOn_const (c:=μ*p))
    (show TestOn D X from fun _ _ => d.contDiffAt)
  have a : Continuous (fun y => μ * ρ * ⟪X y,acceleration R 0 y⟫) :=
    continuous_const.mul (d.continuous.inner r)
  have l := w X d h j
  rw [launch_work z,integral_add i ((a.continuousOn.integrableOn_compact e.cp).mono_set
    subset_closure),equilibrium_zero e d (j.trans inc),zero_add,integral_const_mul] at l
  exact (mul_eq_zero.mp l).resolve_left m

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
