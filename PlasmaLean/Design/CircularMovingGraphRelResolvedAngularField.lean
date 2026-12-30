/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularCompare

/-! # A time interval common to all sufficiently fine regularizations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {D H : ℕ → Flight.Field} {I : Space → Space} {η : ℝ} {γ : ℕ → ℝ}
    {α : Fin 6 → ℝ} {ψ : Phase → ℝ}


/-- Only local convergence of the fields at launch is needed, measured
uniformly in time on a sufficiently short common interval. -/
def FieldLimit (D H : ℕ → Flight.Field) (I : Space → Space) :=
  Continuous I ∧ ∀ A : ℝ, ∀ η > (0:ℝ), ∃ τ ∈ Ioc (0:ℝ) 1, ∀ᶠ n : ℕ in atTop,
    ∀ s ∈ Icc (0:ℝ) τ, fieldError ((D n).val s) ((H n).val s) I A ≤ η

theorem FieldLimit.advective (h : FieldLimit D H I) (e A R B : ℝ) (p : 0 < η) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (0:ℝ) τ,
      ∀ F : Phase → ℝ, TestProfile F → (∀ z ∉ cylinder A R, derivative F z = 0) →
      (∀ z, ‖derivative F z‖ ≤ B) →
      Bound (advect e ((D n).val s) ((H n).val s) F - advect e 0 I F) η := by
  obtain ⟨δ,q,j⟩ := advect_near e A R B h.1 p
  obtain ⟨τ,a,b⟩ := h.2 (A+1) δ q
  refine ⟨τ,a,b.mono fun n u s v => ?_⟩
  exact j _ _ ((D n).diff s).continuous ((H n).diff s).continuous (u s v)

/-- Small scalar multiplication, including the zero coefficient case. -/
theorem small_time (C : ℝ) (p : 0 < η) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) τ, s*C ≤ η := by
  have j : 0 < η/(|C|+1) := by positivity
  refine ⟨min (η/(|C|+1)) 1,⟨lt_min j zero_lt_one,min_le_right ..⟩,?_⟩
  intro s h
  exact (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) h.1).trans
      ((le_div_iff₀ (by positivity)).mp (h.2.trans (min_le_left ..)))

theorem FieldLimit.corrector (h : FieldLimit D H I) (e : ℝ) (p : 0 < η)
    (j : Annular ψ) (q : ∀ i, 0 ≤ α i) (g : ∀ n, 0 < γ n) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (0:ℝ) τ,
      Bound (s • ψ) η ∧
      Bound (s • (jump (fun i r => α i/r^3) (γ n) ψ -
        advect e ((D n).val s) ((H n).val s) ψ)) η := by
  have f := j.toSmooth.test
  obtain ⟨A,R,b⟩ := f.cylinder
  obtain ⟨B,_,y⟩ := f.peak
  obtain ⟨τ,a,z⟩ := h.advective e A R B zero_lt_one
  obtain ⟨C,_,c⟩ := j.jump_bound q
  have w := self_bound (f.advect_mem e continuous_zero h.1)
  obtain ⟨τ₁,r,g₁⟩ := small_time (size ψ) p
  obtain ⟨τ₂,u,g₂⟩ := small_time (C + (1 + size (advect e 0 I ψ))) p
  refine ⟨min τ (min τ₁ τ₂),⟨lt_min a.1 (lt_min r.1 u.1),(min_le_left ..).trans a.2⟩,?_⟩
  filter_upwards [z] with n v s hs
  have t := v s (Icc_subset_Icc_right (min_le_left ..) hs) ψ f (fun z hz => (b z hz).2) y
  have e := t.add w
  rw [sub_add_cancel] at e
  have l := (self_bound f.mem).smul s
  have m := ((c _ (g n)).sub e).smul s
  rw [abs_of_nonneg hs.1] at l m
  obtain ⟨_,a,b⟩ := by simpa only [le_min_iff] using hs.2
  exact ⟨l.mono (g₁ s ⟨hs.1,a⟩),m.mono (g₂ s ⟨hs.1,b⟩)⟩

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
