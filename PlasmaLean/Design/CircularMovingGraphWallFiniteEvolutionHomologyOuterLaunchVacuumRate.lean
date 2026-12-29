/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCross

/-! # First variation of the exterior Maxwell work for independent tests -/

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

variable {D W : Set Space} {B V X Y Z : Space → Space} {x : Space} {R Q : ℝ → Space ≃ₜ Space}
    {t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient
variable {d : ℝ × Space}


def materialPair (D : Set Space) (B Y Z : Space → Space) (p : ℝ) :=
  ∫ x in D, Material.contract (stressRate (B x) p (fderiv ℝ Y x)) (fderiv ℝ Z x)

def vacuumRate (s : Side D B) (c : ContDiff ℝ 1 Y) (b : ContDiff ℝ 1 Z) :=
  materialPair D B Y Z 0 - ⟪hidden s b,hidden s c⟫

variable (s : Side D B) (c : Regular R) (z : R 0 = Homeomorph.refl _)
    (b : ContDiff ℝ 2 Z)
include s c z b

theorem quadratic_rate {u : ℝ → ShellL2 D}
    (u₀ : u 0 = (side_mem s).toLp B) (d : HasDerivAt u (-(hidden s (vel_reg c))) 0)
    {A : ℝ → Op D} {H : Op D} (p : OperatorPath D (stressMetric R Z) A H) :
    HasDerivAt (fun t => ⟪A t (u t),u t⟫)
      (vacuumRate s (vel_reg c) (b.of_le (by norm_num))) 0 := by
  have a := (p.path.clm_apply d).inner ℝ d
  have e : ⟪H ((side_mem s).toLp B),(side_mem s).toLp B⟫ =
      materialPair D B (Material.velocity R 0) Z 0 := by
    rw [p.derivative.toLp_pair]
    exact setIntegral_congr_fun s.md (fun x _ => stress_metric_rate c z Z x (B x))
  have g : hidden s (vel_reg c) ∈ invisibleSpace D :=
    (invisibleSpace D).starProjection_apply_mem _
  have h := stress_cross s (b.of_le (by norm_num)) z p.local_action.self_of_nhds g
  rw [u₀,inner_neg_right,map_neg,inner_add_left,inner_neg_left,e] at a
  rw [vacuumRate,← h]
  convert a using 1
  ring

omit z in
theorem quadratic_work {A : Op D} (p : Acts D (stressMetric R Z t) A)
    (r : Chart W V (R t)) (o : Gap.Optimizer D B R t Y) :
    ⟪A ((o.mem s).toLp Y),(o.mem s).toLp Y⟫ =
      ∫ y in R t '' D, first (Z ∘ (R t).symm) (pushField (R t) Y) 0 y := by
  have a := piola_spatial s.md c (t:=t) (fun x _ => Gap.positive r x) Y 0 0 0 (4/3)
    (W:=Z) (fun x _ => b.differentiable (by norm_num) x)
  simp only [spatialWork,piolaWork,zero_mul,mul_zero,add_zero] at a
  rw [p.toLp_pair,← a]
  apply setIntegral_congr_fun s.md
  intro x _
  dsimp only
  rw [law_eq (Gap.positive r x),zero_mul,stress_metric_law Z _ (Gap.positive r x)]

/-- The derivative is for an independent material test, even if the
varying vacuum fields are only supplied pointwise in time. -/
theorem vacuum_derivative (vis : (side_mem s).toLp B ∈ (invisibleSpace D)ᗮ) :
    ∃ f : ℝ → ℝ, HasDerivAt f (vacuumRate s (vel_reg c) (b.of_le (by norm_num))) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ V, Chart W V (R t) →
        ∀ Y, Gap.Static D B (R t) Y →
          f t = ∫ y in R t '' D, first (Z ∘ (R t).symm) Y 0 y := by
  obtain ⟨u,e,d,h⟩ := projected s vis c z
  obtain ⟨A,H,p⟩ := operator_path (stress_metric_smooth c z b) s.cp s.md
  refine ⟨_,quadratic_rate s c z b e d p,?_⟩
  filter_upwards [h,p.local_action] with t ht at₀ V a Y l
  obtain ⟨P,o,rfl⟩ := l.reference s a
  rw [ht P o]
  exact quadratic_work s c b at₀ a o

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
