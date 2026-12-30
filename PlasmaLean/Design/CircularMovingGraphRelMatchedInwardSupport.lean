/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInwardInterval

/-! # First and last visits to a compact load along a ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank InnerProductSpace
open scoped Classical
namespace Mollifier.Inward
variable {O W : Set Space} {b : Surface O} {d : Space → ℝ}
variable {r h K M q t s : ℝ} {a x y z v : Space}
open Ray (times time_pos)
variable {D : Space → ℝ}


variable {f : Space → Space}

theorem supported (e : Residual.Estimates b r M f) :
    tsupport f ⊆ cthickening r (frontier O) :=
  closure_minimal (fun x h => by_contra fun k => h (e.off x k)) isClosed_cthickening

def visits (f : Space → Space) (z v : Space) :=
  times ∩ (fun t => Ray.base t z v) ⁻¹' tsupport f

theorem compact_visits (f : Space → Space) (z v : Space) :
    IsCompact (visits f z v) :=
  Ray.time_compact.of_isClosed_subset
    ((base_continuous z v).preimage_isClosed_of_isClosed
      Ray.time_compact.isClosed (isClosed_tsupport _)) inter_subset_left

theorem shorten {I : Set ℝ} (i : I ⊆ times) (t : visits f z v ⊆ I)
    {F : Space → ℝ} (j : ∀ x ∉ tsupport f, F x = 0) :
    ∫ s in times, F (Ray.base s z v) = ∫ s in I, F (Ray.base s z v) := by
  have a : ∀ᵐ s ∂volume.restrict times, s ∉ I → F (Ray.base s z v) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact fun m => j _ (fun k => m (t ⟨hs,k⟩))
  have h := setIntegral_eq_integral_of_ae_compl_eq_zero a
  rw [Measure.restrict_restrict_of_subset i] at h
  exact h.symm

theorem shorten_value {I : Set ℝ} (i : I ⊆ times) (t : visits f z v ⊆ I) :
    ∫ s in times, ‖f (Ray.base s z v)‖ = ∫ s in I, ‖f (Ray.base s z v)‖ :=
  shorten (F:=fun y => ‖f y‖) i t fun _ j => by rw [image_eq_zero_of_notMem_tsupport j,norm_zero]

theorem shorten_derivative {I : Set ℝ} (i : I ⊆ times) (t : visits f z v ⊆ I) :
    ∫ s in times, ‖fderiv ℝ f (Ray.base s z v)‖ =
      ∫ s in I, ‖fderiv ℝ f (Ray.base s z v)‖ :=
  shorten (F:=fun y => ‖fderiv ℝ f y‖) i t fun _ j => by
    rw [fderiv_of_notMem_tsupport ℝ j,norm_zero]

end Mollifier.Inward

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
