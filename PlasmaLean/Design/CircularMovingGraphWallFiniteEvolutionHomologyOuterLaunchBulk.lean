/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStress

/-! # Factoring the change in material work through time -/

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

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


def bulk (D : Set Space) (B : Space → Space) (R : ℝ → Space ≃ₜ Space) (μ p t : ℝ) :=
  ∫ x in D, Material.contract (secant (piolaAt B R μ p (4/3)) t x) (Material.Fdot R t x)

theorem bulk_cont (s : Side D B) (c : Regular R) (j : Oriented R 0 D) (μ p : ℝ) :
    ContinuousAt (bulk D B R μ p) 0 := by
  have inst : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact
      (measure_mono subset_closure).trans_lt s.cp.measure_lt_top⟩
  have v₀ : ∀ᵐ x ∂volume.restrict D, x ∈ closure D :=
    (ae_restrict_mem s.md).mono fun _ hx => subset_closure hx
  unfold bulk
  apply continuous_integral s.cp v₀
  intro x hx
  obtain ⟨U,o,e,a⟩ := s.ext
  have g := smooth_stress c (j _ hx) (a.contDiffAt (o.mem_nhds (e hx))) μ p
  filter_upwards [secant_near g] with y l
  exact contract_cont l (continuous_Fdot c).continuousAt

theorem trial_work (s : Side D B) (c : Regular R) (j : Oriented R t D)
    (z : R 0 = Homeomorph.refl _) (μ p : ℝ) :
    t * bulk D B R μ p t =
      (∫ x in D, piolaWork B R μ p 0 (4/3) t (Material.velocity R t) x) -
        (∫ x in D, first (Material.velocity R t) B (μ*p) x) := by
  have v : ContDiff ℝ 1 (Material.velocity R t) :=
    (smooth_velocity c).comp (contDiff_const.prodMk contDiff_id)
  have m := side_mem s
  have g := piola_integrable c j s.cp s.md m μ p 0 (4/3) (fun _ _ => v.contDiffAt)
  have b := first_integrable s.cp s.md m (continuousOn_const (c:=μ*p)) (fun _ _ => v.contDiffAt)
  rw [bulk,← integral_const_mul,← integral_sub g b]
  apply setIntegral_congr_fun s.md
  intro x _
  dsimp only
  rw [← contract_mul,secant_mul,contract_diff,first_stress z,piolaWork,
    Fdot_eq c,contract_first,mul_zero,zero_mul,add_zero]

/-- Only the first spatial derivative of the initial velocity enters
the leading bulk work. -/
def stressRate (b : Space) (p : ℝ) (L : Matrix) :=
  fderiv ℝ (law b p) (ContinuousLinearMap.id ℝ Space) L

theorem law_diff (b : Space) (p : ℝ) :
    DifferentiableAt ℝ (law b p) (ContinuousLinearMap.id ℝ Space) := by
  let A := ContinuousLinearMap.id ℝ Space
  have i : A.IsInvertible := by
    exact ⟨ContinuousLinearEquiv.refl ℝ Space,rfl⟩
  have j : 0 < A.det := by rw [show A.det = 1 from LinearMap.det_id]; exact zero_lt_one
  exact (law_smooth (contDiffAt_id (x:=A)) (contDiffAt_const (c:=b)) p j i).differentiableAt one_ne_zero

theorem initial_stress (c : Regular R) (z : R 0 = Homeomorph.refl _)
    (h : ∀ s, 0 < Material.J R s x) (B : Space → Space) (μ p : ℝ) :
    secant (piolaAt B R μ p (4/3)) 0 x =
      stressRate (B x) (μ*p) (Material.Fdot R 0 x) := by
  have j : Material.F R 0 x = ContinuousLinearMap.id ℝ Space := by
    rw [Material.F,z]; exact fderiv_id
  have b : DifferentiableAt ℝ (law (B x) (μ*p)) (Material.F R 0 x) := j.symm ▸ law_diff _ _
  have d := b.hasFDerivAt.comp_hasDerivAt 0 (rate_F c 0 x)
  rw [secant,dslope_same,stressRate,← j]
  exact (d.congr_of_eventuallyEq (Eventually.of_forall fun s => law_eq (h s) B μ p)).deriv

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
