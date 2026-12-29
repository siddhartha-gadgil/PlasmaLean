/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularUniform

/-! # Uniform spatial support of the angular derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ}

variable {a : Preparation} {c q R C K : ℝ} {Ω : Set Space}
  {x : Zone a c 1} {D : Data}
  (l : SpatialLaunch x q R C K Ω D)

local notation "Phase₀" => Flight.Species.Phase
local notation "m₀" => Flight.Species.ν

variable {α : Fin 6 → ℝ} (p : ∀ i, 0 ≤ α i) {s : ℝ}


def cylinder (A R : ℝ) : Set Phase₀ :=
  closedBall 0 A ×ˢ (univ ×ˢ closedBall 0 R)

theorem cylinder_compact (A R : ℝ) : IsCompact (cylinder A R) :=
  (isCompact_closedBall ..).prod (isCompact_univ.prod (isCompact_closedBall ..))

theorem ae_polar : ∀ᵐ z ∂m₀, z.2.2 ≠ 0 := by
  rw [ae_iff]
  simp only [not_ne_iff]
  change volume.prod (Measure.count.prod volume) {z : Phase₀ | z.2.2 = 0} = 0
  have e : {z : Phase₀ | z.2.2 = 0} =
      univ ×ˢ (univ ×ˢ ({0} : Set Space)) := by ext; simp
  rw [e,Measure.prod_prod,Measure.prod_prod,measure_singleton,mul_zero,mul_zero]

theorem derivative_continuous {F : Phase₀ → ℝ} (c : ∀ i, ContDiff ℝ 1 (slot F i)) :
    Continuous (derivative F) := by
  have a : Continuous (fun z : Fin 6 × Space × Space =>
        derivative F (z.2.1,z.1,z.2.2)) :=
    continuous_prod_of_discrete_left.mpr fun i => (c i).continuous_fderiv (by simp)
  exact a.comp (show Continuous (fun z : Phase₀ => (z.2.1,z.1,z.2.2)) by fun_prop)

theorem derivative_outside {F : Phase₀ → ℝ} {D : Set Phase₀}
    (hc : IsClosed D) (h : ∀ z ∉ D, F z = 0) {z : Phase₀} (hz : z ∉ D) :
    derivative F z = 0 := by
  have c : Continuous (fun y : Space × Space => (y.1,z.2.1,y.2)) := by fun_prop
  have e : slot F z.2.1 =ᶠ[𝓝 (z.1,z.2.2)] fun _ => 0 := by
    filter_upwards [(c.tendsto (z.1,z.2.2)).eventually (hc.isOpen_compl.mem_nhds hz)]
      with y hy
    exact h _ hy
  rw [derivative,e.fderiv_eq]
  simp

include l

theorem angular_cylinder :
    ∃ A > (0:ℝ), ∀ (ν : Fin 6 → ℝ → ℝ) (s : ℝ) (z : Phase₀), z ∉ cylinder A R →
      angular x q D ν s z = 0 ∧ derivative (angular x q D ν s) z = 0 := by
  obtain ⟨A,w,h⟩ := piece_ball l
  have r (ν : Fin 6 → ℝ → ℝ) (s : ℝ) (z : Phase₀) (m : z ∉ cylinder A R) :
      angular x q D ν s z = 0 := by
    unfold angular limitTrace evolve
    apply Finset.sum_eq_zero
    intro k _
    apply mul_eq_zero_of_right
    by_contra e
    exact m ⟨mem_closedBall_zero_iff.mpr (h k _ _ _ e).1,mem_univ _,
      mem_closedBall_zero_iff.mpr (h k _ _ _ e).2⟩
  exact ⟨A,w,fun ν s z m => ⟨r ν s z m,
    derivative_outside (cylinder_compact A R).isClosed (r ν s) m⟩⟩

theorem derivative_majorant :
    ∃ b : Phase₀ → ℝ, MemLp b 2 m₀ ∧ ∀ (α : Fin 6 → ℝ), (∀ i, 0 ≤ α i) →
      ∀ s : ℝ, 0 ≤ s → ∀ z, ‖derivative (angular x q D (fun i r => α i / r^3) s) z‖ ≤ b z := by
  obtain ⟨A,_,a⟩ := angular_cylinder l
  obtain ⟨B,_,d⟩ := derivative_uniform l
  have c := cylinder_compact A R
  refine ⟨_,memLp_indicator_const _ c.measurableSet.nullMeasurableSet B
    (Or.inr c.measure_lt_top.ne),?_⟩
  intro α p s hs z
  by_cases h : z ∈ cylinder A R
  · rw [Set.indicator_of_mem h]
    exact d α p s hs z
  rw [Set.indicator_of_notMem h,(a _ _ _ h).2,norm_zero]

include p

theorem derivative_strong :
    Tendsto (fun s => eLpNorm (derivative (angular x q D (fun i r => α i / r^3) s) -
      derivative (launch x q D)) 2 m₀) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b,m,d⟩ := derivative_majorant l
  have i : Continuous (derivative (launch x q D)) :=
    derivative_continuous (fun i => (l.smooth i).smooth.of_le (by simp))
  have a (s : ℝ) (hs : 0 < s) : Continuous
      (derivative (angular x q D (fun i r => α i / r^3) s) - derivative (launch x q D)) :=
    (derivative_continuous (angular_slot l p hs)).sub i
  have h : Tendsto (fun s => eLpNorm (fun z =>
      ‖derivative (angular x q D (fun i r => α i / r^3) s) z - derivative (launch x q D) z‖)
      2 m₀) (𝓝[>] 0) (𝓝 0) := by
    refine strong_zero (m.add m) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (a s hs).norm.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have q := d α p 0 le_rfl
      rw [angular_zero] at q
      refine Eventually.of_forall fun z => ?_
      rw [abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le ..).trans (add_le_add (d α p s (le_of_lt hs) z) (q z))
    · filter_upwards [ae_polar] with z hz
      simpa using ((derivative_limit l p hz).sub_const (derivative (launch x q D) z)).norm
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact eLpNorm_norm _ (a s hs).aestronglyMeasurable

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
