/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFamily

/-! # The simultaneous optimizer in a fixed Hilbert space -/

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
    {s t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient


variable {P : Plane → Space ≃ₜ Space}

theorem resolution {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (N : Submodule ℝ E) [N.HasOrthogonalProjection] (b : E)
    {M : Plane → E →L[ℝ] E} (m : ContDiffAt ℝ 13 M 0)
    (z : M 0 = ContinuousLinearMap.id ℝ E) :
    ContDiffAt ℝ 13 (fun p => Weighted.solution N (M p) b) 0 ∧
      ∀ᶠ p in 𝓝 (0:Plane), (Weighted.system N (M p)).IsInvertible := by
  have t : Tendsto M (𝓝 0) (𝓝 (ContinuousLinearMap.id ℝ E)) := z ▸ m.continuousAt.tendsto
  have r := (t.eventually (Weighted.near N)).mono fun _ h => h.1
  refine ⟨?_,r⟩
  have s : ContDiffAt ℝ 13 (fun p => Weighted.system N (M p)) 0 :=
    contDiffAt_const.add (contDiffAt_const.clm_comp (m.sub contDiffAt_const))
  exact ((r.self_of_nhds.contDiffAt_map_inverse.comp (f:=fun p => Weighted.system N (M p)) 0 s).clm_apply contDiffAt_const)

theorem ChartFamily.solution (h : ChartFamily W P) (b : Side D B)
    (g : (side_mem b).toLp B ∈ (invisibleSpace D)ᗮ) :
    ∃ u : Plane → ShellL2 D, ContDiffAt ℝ 13 u 0 ∧
      ∀ᶠ p in 𝓝 (0:Plane), ∀ Z, ∀ o : Gap.Optimizer D B (fun _ => P p) 0 Z,
        u p = (o.mem b).toLp Z := by
  obtain ⟨A,d,e⟩ := h.coefficients matrixGram (fun j _ => gram_regular j)
  let M := fun p => Persist.multiplier D (A p)
  have s : ContDiffAt ℝ 13 M 0 := (Persist.multiplier D).contDiff.contDiffAt.comp _ d
  have a : ∀ᶠ p in 𝓝 (0:Plane), Acts D (gram (fun _ => P p) 0) (M p) := by
    filter_upwards [e] with p hp z
    filter_upwards [multiplier_apply (A p) z] with x hx
    rw [hx,hp x]
    rfl
  have z : M 0 = ContinuousLinearMap.id ℝ _ := by
    ext1 v
    apply Lp.ext
    filter_upwards [a.self_of_nhds v] with x hx
    rw [hx,gram_zero (R:=fun _ => P 0) h.initial]
    rfl
  obtain ⟨f,t⟩ := resolution (invisibleSpace D) ((side_mem b).toLp B) s z
  refine ⟨_,f,?_⟩
  filter_upwards [a,t] with p ap tp Z o
  exact optimizer_solution b g ap tp o

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
