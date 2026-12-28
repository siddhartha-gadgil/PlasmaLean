/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionVirial

/-! # Recovering a common field bound from one charged acceleration bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

/-- Every field has a transverse momentum at any positive radius. -/
theorem transverse (B : Space) {r : ℝ} (p : 0 < r) :
    ∃ v : Space, ‖v‖ = r ∧ ⟪v,B⟫ = 0 := by
  have j : ¬Function.Injective (innerSL ℝ B).toLinearMap := by
    intro h
    have e := LinearMap.finrank_le_finrank_of_injective h
    norm_num [Space] at e
  obtain ⟨x,y,h,n⟩ := Function.not_injective_iff.mp j
  change ⟪B,x⟫ = ⟪B,y⟫ at h
  refine ⟨r • NormedSpace.normalize (x-y),?_,?_⟩
  · rw [norm_smul,NormedSpace.norm_normalize (sub_ne_zero.mpr n),
      Real.norm_of_nonneg p.le,mul_one]
  rw [real_inner_comm,NormedSpace.normalize,real_inner_smul_right,
    real_inner_smul_right,inner_sub_right,h,sub_self,mul_zero,mul_zero]

/-- Controlling a single Lorentz acceleration on a fixed open momentum
ball bounds both fields, independently of the occupied momenta. -/
theorem field_bound {m q R M : ℝ} (pm : 0 < m) (pq : 0 < q)
    (pr : 0 < R) (pn : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ E B : Space,
      (∀ᵐ p ∂PhaseMoment.cap R, ‖q • (E + cross (Average.V m p) B)‖ ≤ M) →
      ‖E‖ ≤ K ∧ ‖B‖ ≤ K := by
  let r := R/2
  let v := (Real.sqrt (m^2 + r^2))⁻¹ * r
  have a : 0 < r := half_pos pr
  have b : 0 < v := by unfold v; positivity
  let u := M/q
  have c : 0 ≤ u := div_nonneg pn pq.le
  refine ⟨max u ((u+u)/v),c.trans (le_max_left ..),?_⟩
  intro E B w
  have e (p : Space) (hp : p ∈ ball (0:Space) R) : ‖E + cross (Average.V m p) B‖ ≤ u := by
    have d := Measure.dense_of_ae ((ae_restrict_iff' measurableSet_ball).mp w)
    have co : Continuous (fun p => E + cross (Average.V m p) B) := continuous_const.add
      (continuous_cross.comp ((Average.V_smooth pm).continuous.prodMk continuous_const))
    have j : IsClosed {p : Space | ‖q • (E + cross (Average.V m p) B)‖ ≤ M} :=
      isClosed_le (co.const_smul q).norm continuous_const
    have su : ball (0:Space) R ∩ {z | z ∈ ball (0:Space) R →
        ‖q • (E + cross (Average.V m z) B)‖ ≤ M} ⊆
        {p : Space | ‖q • (E + cross (Average.V m p) B)‖ ≤ M} :=
      fun _ h => h.2 h.1
    have k := closure_minimal su j (isOpen_ball.inter_closure ⟨hp,d p⟩)
    change ‖q • (E + cross (Average.V m p) B)‖ ≤ M at k
    rw [norm_smul,Real.norm_of_nonneg pq.le,mul_comm] at k
    exact (le_div_iff₀ pq).mpr k
  have e₀ : ‖E‖ ≤ u := by
    simpa [Average.V,← crossBilinear_apply] using e 0 (mem_ball_self pr)
  obtain ⟨p,hp,l⟩ := transverse B a
  have k := e p (mem_ball_zero_iff.mpr (hp.trans_lt (half_lt_self pr)))
  have x : ‖cross (Average.V m p) B‖ ≤ u+u := by
    simpa using (norm_sub_le (E + cross (Average.V m p) B) E).trans (add_le_add k e₀)
  have o : ⟪Average.V m p,B⟫ = 0 := by rw [Average.V,real_inner_smul_left,l,mul_zero]
  rw [cross,InnerProductGeometry.norm_ofLp_crossProduct,
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp o,
    Real.sin_pi_div_two,mul_one,Average.V,norm_smul,Collision.H,hp,
    Real.norm_of_nonneg (by positivity),mul_comm] at x
  exact ⟨e₀.trans (le_max_left ..),((le_div_iff₀ b).mpr x).trans (le_max_right ..)⟩

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
