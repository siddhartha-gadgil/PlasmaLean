/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressInitial
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceWeak

/-! # Compact difference of the two stationary stresses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

/-- Test a weakly divergence-free field by a coordinate equal to a
linear function on the whole support of the field. -/
theorem work {U A : Set Space} {Y : Space → Space} (o : IsOpen U)
    (c : IsCompact A) (sub : A ⊆ U) (off : ∀ x ∉ A, Y x = 0)
    (w : Stress.WeakSolenoidal U Y) (e : Space) :
    Integrable (fun x => ⟪Y x,e⟫) ∧ (∫ x, ⟪Y x,e⟫) = 0 := by
  obtain ⟨χ,s,_,one,k,l⟩ := c.exists_contDiff_cutoff_eventuallyEq_one o sub
  let T := innerSL ℝ e
  let f := fun x => χ x * T x
  have h (x) : ⟪Y x,e⟫ = fderiv ℝ f x (Y x) := by
    by_cases a : x ∈ A
    · have eq : f =ᶠ[𝓝 x] T := by
        filter_upwards [one x a] with z hz
        simp [f,hz]
      rw [eq.fderiv_eq,T.hasFDerivAt.fderiv,real_inner_comm]
      rfl
    rw [off x a,inner_zero_left,map_zero]
  simp_rw [h]
  exact w f ((s.of_le (by simp)).mul T.contDiff) k.mul_right
    (tsupport_mul_subset_left.trans l)

/-- The corrected row is classical in the vessel. Its difference with
the discontinuous equilibrium row is only tested weakly. -/
theorem weak_difference (p : 0 < r) (a : Correction J r M S)
    (d : ∀ x ∈ v.W, ∀ e, fieldDiv (LaunchStress.corrected J r S e) x = 0)
    (e : Space) :
    Stress.WeakSolenoidal v.W (fun x => LaunchStress.corrected J r S e x - reference v x e) := by
  have c : ContDiffOn ℝ 1 (LaunchStress.corrected J r S e) v.W := by
    intro x hx
    have u := row_diff ((pressure_smooth J p).of_le (by simp) |>.contDiffAt)
      (vessel_field p (subset_closure hx)).1 e
    exact (u.add ((a.smooth e).of_le (by simp) |>.contDiffAt)).contDiffWithinAt
  intro ψ s k sub
  obtain ⟨G,g,h,j⟩ := Stress.localize v.wall.wall.op isClosed_univ c
    (fun x i => d x i e) s k (fun _ q => sub q.1)
  obtain ⟨b,z⟩ := reference_weak v e ψ s k sub
  have eq (x) := (j x (mem_univ x)).2.symm
  have i := integrable_fieldDiv g h.isCompact (fun _ m => image_eq_zero_of_notMem_tsupport m)
  simp_rw [map_sub,eq]
  exact ⟨i.sub b,by rw [integral_sub i b,z,integral_fieldDiv_eq_zero g h,sub_zero]⟩

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
