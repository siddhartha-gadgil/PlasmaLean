/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinAct

/-! # Exact finite bulk momentum for the corrected material chart -/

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

namespace Galerkin

open Quadratic

variable {ι : Type} [Fintype ι] {D : Set Space}
    {Y W : ι → Space → Space} {F : Space → Space} {x : Space} {t : ℝ}
variable {B X : Space → Space} {S : ℝ → Space ≃ₜ Space}
    {μ σ q γ : ℝ} {K Ω : Set Space}
variable {T : ℝ → Space ≃ₜ Space} {z : ℝ → ι → ℝ} {U : Set Space}


/-- One weak interior momentum observation. -/
def Observed (D : Set Space) (B : Space → Space) (T : ℝ → Space ≃ₜ Space)
    (μ q σ γ t : ℝ) (X : Space → Space) :=
  (∫ x in D, piolaWork B T μ q σ γ t X x) = 0

theorem int_pair (a : Side D B) {X V : Space → Space} (b : Continuous X) (c : Continuous V) :
    IntegrableOn (fun x => ⟪X x,V x⟫) D :=
  ((b.inner c).continuousOn.integrableOn_compact a.cp).mono_set subset_closure

theorem Dual.read (h : Dual D W Y) (b : Side D B) (i : ι) (u : ι → ℝ) :
    pairing D (W i) (shift Y u) = u i := by
  classical
  have r (j : ι) := int_pair b (h.tests i).1.continuous (h.smooth j).continuous
  unfold pairing shift
  simp_rw [inner_sum,real_inner_smul_right]
  rw [integral_finsetSum _ (fun j _ => (r j).const_mul (u j))]
  have e (j : ι) : (∫ x in D, u j * ⟪W i x,Y j x⟫) =
      u j * (if i = j then 1 else 0) := by
    rw [integral_const_mul,← h.pair i j]
    rfl
  simp [e]

theorem Dual.balance (h : Dual D W Y) (b : Side D B) (a : Regular S)
    (c : CollarMotion Ω U T) (e : Acts S T Y z)
    (l : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j,
      (∫ x in D, integrand S Y B μ q σ γ (t,z t) (observe (W j) x)) +
        μ*σ*deriv (deriv z) t j = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, Observed D B T μ q σ γ t (W j) := by
  filter_upwards [l,e.frame_eq a h.toColumns,e.accel a] with t i j k w
  let v := deriv (deriv z) t
  have p : (fun x => integrand S Y B μ q σ γ (t,z t) (observe (W w) x)) =
      fun x => piolaWork B T μ q σ γ t (W w) x - μ*σ*⟪W w x,shift Y v x⟫ := by
    ext1 x
    simp only [piolaWork,tensor_eq (c.positive _ _),j,k,Pi.add_apply,
      inner_add_right,integrand,observe,v]
    ring
  have r := piola_integrable c.regular (fun x _ => c.positive t x) b.cp b.md (side_mem b)
    μ q σ γ (W:=W w) (fun _ _ => (h.tests w).1.contDiffAt)
  have d := int_pair b (h.tests w).1.continuous (h.slice v).continuous
  have f : (∫ x in D, ⟪W w x,shift Y v x⟫) = v w := h.read b w v
  have y := i w
  rw [p,integral_sub r (d.const_mul (μ*σ)),integral_const_mul,f] at y
  exact (sub_add_cancel _ _).symm.trans y

theorem finite_motion (a : CollarMotion K U S) (b : Side D B) (h : Dual D W Y)
    (m : μ*σ ≠ 0) (n : PiolaBalance D B S μ q σ γ 0)
    (l : K ⊆ Ω) (g : D ⊆ Ω) (r : Ω ⊆ U) :
    ∃ T z, CollarMotion Ω U T ∧ Acts S T Y z ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, Observed D B T μ q σ γ t (W j) := by
  obtain ⟨z,c,e,f⟩ := trajectory a.reg a.initial b h m n
  obtain ⟨T,k,y⟩ := realize a h.toColumns c e l g r
  exact ⟨T,z,k,y,h.balance b a.regular k y f⟩

end Galerkin

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
