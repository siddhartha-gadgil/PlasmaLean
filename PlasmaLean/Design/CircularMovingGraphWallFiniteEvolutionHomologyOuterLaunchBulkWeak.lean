/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchWallFull

/-! # Piola balance tested in the open shell determines its two fluxes -/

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


theorem residual_ae {B : Space → Space}
    (o : IsOpen Ω) (k : IsCompact (closure Ω))
    (c : ContDiff ℝ 1 X) (a : ContDiff ℝ 1 V)
    (e : EqOn V (surfaceVector B Q μ q γ t X) Ω)
    (b : PiolaBalance Ω B Q μ q σ γ t)
    (i : IntegrableOn (fun x => piolaWork B Q μ q σ γ t X x - fieldDiv V x) Ω) :
    ∀ᵐ x ∂volume, x ∈ Ω → piolaWork B Q μ q σ γ t X x = fieldDiv V x := by
  let f := fun x => piolaWork B Q μ q σ γ t X x - fieldDiv V x
  have z : ∀ᵐ x ∂volume, x ∈ Ω → f x = 0 := by
    apply o.ae_eq_zero_of_integral_contDiff_smul_eq_zero i.locallyIntegrableOn
    intro φ d h j
    have d₁ := d.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have r := b (φ • X) (d₁.smul c) h.smul_right
      ((tsupport_smul_subset_left φ X).trans j)
    have y : EqOn (φ • V) 0 Ωᶜ := by
      intro x hx
      rw [Pi.smul_apply',image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from
        fun g => hx (j g)),zero_smul,Pi.zero_apply]
    have l := Rest.zero_div k o.measurableSet (d₁.smul a) h.smul_right y
    have m : IntegrableOn (fun x => φ x * f x) Ω :=
      i.continuousOn_mul_of_subset d₁.continuous.continuousOn k o.measurableSet subset_closure
    have g : EqOn (piolaWork B Q μ q σ γ t (φ • X))
        (fun x => fieldDiv (φ • V) x + φ x * f x) Ω :=
      fun x hx => Outer.Affine.product d₁ c a (e hx) σ
    simp only [smul_eq_mul]
    rw [setIntegral_congr_fun o.measurableSet g,integral_add (Rest.div_int k (d₁.smul a)) m,
      l,zero_add] at r
    rw [← r]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ω) (f:=fun x => φ x * f x)
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from
        fun g => hx (j g)),zero_mul])).symm
  filter_upwards [z] with x hx v
  exact sub_eq_zero.mp (hx v)

def OpenShell (v : TraceVacuum l j A M G F) :=
  core v.S v.w \ closure (core v.R v.z)

include u in
theorem shell_null :
    core v.S v.w \ core v.R v.z =ᵐ[volume] OpenShell v := by
  have n := graph_range_null (v.dom.inner.contDiff_torusMap.differentiable (by norm_num))
  have y : ∀ᵐ x ∂volume, x ∉ range (Forms.torusMap v.R v.z) := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using n
  filter_upwards [y] with x hx
  refine ⟨fun g => ⟨g.1,fun h => hx ((Faces.first u).symm.subset ⟨h,?_⟩)⟩,
    fun g => ⟨g.1,fun h => g.2 (subset_closure h)⟩⟩
  exact fun i => g.2 (interior_subset i)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
