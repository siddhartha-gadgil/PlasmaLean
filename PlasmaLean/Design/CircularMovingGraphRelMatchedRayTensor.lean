/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayEndpoints

/-! # The integrated correction is a symmetric linear map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


theorem inner_exchange {A : Type} [MeasurableSpace A] {μ : Measure A}
    {g k : A → Space} (d : Integrable g μ) (e : Integrable k μ)
    {v w : Space} (h : ∀ y, ⟪g y,w⟫ = ⟪v,k y⟫) :
    ⟪∫ y, g y ∂μ,w⟫ = ⟪v,∫ y, k y ∂μ⟫ := by
  rw [real_inner_comm,← integral_inner d,← integral_inner e]
  exact integral_congr_ae (Eventually.of_forall fun y => (real_inner_comm _ _).trans (h y))

variable {g k : Space → Space → Space}

theorem Localized.slice_integrable (a : Localized g) (t : ℝ) (z : Space) :
    Integrable (fun y => (t⁻¹)^3 • g (base t z y) y) := by
  obtain ⟨L,c,off⟩ := a.ends
  have d : Continuous (fun y => base t z y) := by unfold base; fun_prop
  have e : Continuous (fun y => g (base t z y) y) :=
    a.smooth.continuous.comp (d.prodMk continuous_id)
  have C : Continuous (fun _ : Space => (t⁻¹)^3) := continuous_const
  refine (C.smul e).integrable_of_hasCompactSupport ?_
  exact hasCompactSupport_of_vanish c fun y hy => by simp [off _ _ hy]

theorem slice_exchange (d : Localized g) (e : Localized k) (t : ℝ) (z : Space)
    {v w : Space} (h : ∀ b y, ⟪g b y,w⟫ = ⟪v,k b y⟫) :
    ⟪slice g t z,w⟫ = ⟪v,slice k t z⟫ := by
  refine inner_exchange (d.slice_integrable t z) (e.slice_integrable t z) (fun y => ?_)
  rw [real_inner_smul_left,real_inner_smul_right,h]

theorem sweep_exchange (d : Localized g) (e : Localized k) (z : Space)
    {v w : Space} (h : ∀ b y, ⟪g b y,w⟫ = ⟪v,k b y⟫) :
    ⟪sweep g z,w⟫ = ⟪v,sweep k z⟫ := by
  refine inner_exchange (d.time_integrable z) (e.time_integrable z) (fun s => ?_)
  by_cases l : s < 1
  · rw [start _ l,start _ l]
    exact slice_exchange d e _ _ h
  · have r : 0 < s := zero_lt_one.trans_le (le_of_not_gt l)
    rw [finish _ r,finish _ r]
    exact slice_exchange d.flip e.flip _ _ (fun y b => h b y)

variable {ψ : Space → ℝ} {f : Space → Space}

theorem correction_symmetric (a : Anchor ψ) (h : Balanced f) (v w z : Space) :
    ⟪correction ψ f v z,w⟫ = ⟪v,correction ψ f w z⟫ := by
  rw [correction,correction,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,h.torque]
  exact congrArg (_ + ·) (sweep_exchange (tensor_local a h v)
    (tensor_local a h w) z fun b y => row_symmetric ψ (f y) y b v w)

def stress (a : Anchor ψ) (h : Balanced f) (z : Space) : Space →ₗ[ℝ] Space where
  toFun v := correction ψ f v z
  map_add' u v := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_add_left,correction_symmetric a h,correction_symmetric a h u,
      correction_symmetric a h v,inner_add_left]
  map_smul' c v := by
    apply ext_inner_right ℝ
    intro w
    rw [RingHom.id_apply,real_inner_smul_left,correction_symmetric a h,
      correction_symmetric a h v,real_inner_smul_left]

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
