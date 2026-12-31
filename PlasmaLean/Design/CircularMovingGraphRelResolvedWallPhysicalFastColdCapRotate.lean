/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapTube

/-! # Rotating the cap majorant and evaluating its mass -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

/-- Axial exponential and orthogonal Gaussian in the direction of the normal. -/
def cover (n : Space) (a b₀ : ℝ) (v : Space) : ℝ :=
  Real.exp (-b₀*(‖v‖^2-⟪v,n⟫^2)) *
    halfline a (⟪v,n⟫ + 0.001*(‖v‖^2-⟪v,n⟫^2))

variable {a b₀ : ℝ}

theorem cover_nonneg (n : Space) (a b₀ : ℝ) (v : Space) : 0 ≤ cover n a b₀ v :=
  mul_nonneg (Real.exp_pos _).le (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)

theorem cover_eval (e : ‖n‖ = 1) (h : 0 < a) (k : 0 < b₀) :
    Integrable (cover n a b₀) ∧ ∫ v, cover n a b₀ v = Real.pi/b₀ * a⁻¹ := by
  let w : Space := EuclideanSpace.single 2 (1:ℝ)
  have i : ‖n‖ = ‖w‖ := by simp [w,e]
  let T := Submodule.reflection (ℝ ∙ (n-w))ᗮ
  have l : T n = w := Submodule.reflection_sub i
  let F := Shell.split ∘ T
  have eq : cover n a b₀ = fun v => tube a b₀ (F v) := by
    ext v
    have d : ⟪v,n⟫ = (T v) 2 := by
      rw [← T.inner_map_map v n,l]
      simp [w]
    have u : ‖v‖^2-⟪v,n⟫^2 = ((T v) 0)^2+((T v) 1)^2 := by
      rw [d,← T.norm_map v,Shell.norm_sq_eq]; ring
    rw [cover,u,d]
    rfl
  have mp : MeasurePreserving F volume volume :=
    Shell.measurePreserving_split.comp T.measurePreserving
  obtain ⟨j,m⟩ := tube_eval h k
  have s : AEStronglyMeasurable (tube a b₀) (volume.map F) := by
    rw [mp.map_eq]; exact j.aestronglyMeasurable
  rw [eq]
  refine ⟨mp.integrable_comp_of_integrable j,?_⟩
  rw [← integral_map mp.measurable.aemeasurable s,mp.map_eq,m]

theorem cover_shift (e : ‖n‖ = 1) (h : 0 < a) (k : 0 < b₀) (d : 0 < r) (p : Space) :
    Integrable (fun y => cover n a b₀ (r⁻¹ • (y-p))) ∧
    ∫ y, cover n a b₀ (r⁻¹ • (y-p)) = r^3*(Real.pi/b₀ * a⁻¹) := by
  obtain ⟨j,m⟩ := cover_eval e h k
  refine ⟨(j.comp_smul (inv_ne_zero d.ne')).comp_sub_right p,?_⟩
  rw [integral_sub_right_eq_self (fun u => cover n a b₀ (r⁻¹ • u)),volume.integral_comp_inv_smul,
    Mollifier.dimension,abs_of_pos (pow_pos d 3),smul_eq_mul,m]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
