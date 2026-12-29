/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinStress

/-! # A local Galerkin trajectory for prescribed interior observations -/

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


def force (S : ℝ → Space ≃ₜ Space) (D : Set Space) (B : Space → Space)
    (μ q σ γ : ℝ) (W Y : ι → Space → Space) (p : Parameter ι) (i : ι) :=
  -(∫ x in D, integrand S Y B μ q σ γ p (observe (W i) x))/(μ*σ)

theorem force_smooth (a : Cubic S) (i : S 0 = Homeomorph.refl _)
    (b : Side D B) (h : Dual D W Y) (μ q σ γ : ℝ) :
    ContDiffAt ℝ 1 (force S D B μ q σ γ W Y) 0 := by
  obtain ⟨O,k,l,c⟩ := b.ext
  apply contDiffAt_pi.mpr
  intro j
  have m := (h.tests j).1
  have e : Continuous (observe (W j)) :=
    continuous_id.prodMk (m.continuous.prodMk (m.continuous_fderiv one_ne_zero))
  have u : ContDiffAt ℝ 1
      (fun p => ∫ x in D, integrand S Y B μ q σ γ p (observe (W j) x)) 0 :=
    param_integral b.cp b.md subset_closure e (f:=integrand S Y B μ q σ γ)
      (fun x hx => smooth a i h.toColumns (c.contDiffAt (k.mem_nhds (l hx))) _ _ _ _ _ _)
  exact u.neg.div_const _

theorem force_zero (h : Dual D W Y) (j : ∀ x, 0 < Material.J S 0 x)
    (n : PiolaBalance D B S μ q σ γ 0) : force S D B μ q σ γ W Y 0 = 0 := by
  ext1 i
  obtain ⟨c,k,l⟩ := h.tests i
  have e : (fun x => integrand S Y B μ q σ γ 0 (observe (W i) x)) =
      piolaWork B S μ q σ γ 0 (W i) := by
    ext1 x
    simp only [integrand,observe,frame_zero,piolaWork,tensor_eq (j _),Prod.fst_zero]
  rw [force,e,n _ c k l,neg_zero,zero_div]
  rfl

/-- Validity is local in the coefficient space chosen by W and Y.
There is no lower bound here on the lifetime as more tests are added. -/
theorem trajectory (a : Cubic S) (i : S 0 = Homeomorph.refl _)
    (b : Side D B) (h : Dual D W Y) (m : μ*σ ≠ 0)
    (n : PiolaBalance D B S μ q σ γ 0) :
    ∃ z : ℝ → ι → ℝ, ContDiff ℝ 3 z ∧ Two z 0 0 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ j,
      (∫ x in D, integrand S Y B μ q σ γ (t,z t) (observe (W j) x)) +
        μ*σ*deriv (deriv z) t j = 0 := by
  have v := force_smooth a i b h μ q σ γ
  obtain ⟨z,c,e,f,r⟩ := second_order v
  have g : deriv (deriv z) 0 = 0 := by
    rw [r.self_of_nhds,e]
    exact force_zero h (fun x => by rw [first_J i]; exact zero_lt_one) n
  have d := Twice ((c.of_le (by norm_num : (2:ℕ∞ω) ≤ 3)).contDiffAt (x:=0))
  rw [e,f,g] at d
  refine ⟨z,c,d,?_⟩
  filter_upwards [r] with t g j
  rw [g,force,mul_div_cancel₀ _ m,add_neg_cancel]

end Galerkin

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
