/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelJumpDissipation

/-! # Six angular jumps on phase density spaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelJump
open Fields MeasureTheory Set Filter Topology WaveZone Bath
open scoped ENNReal RealInnerProductSpace

namespace Law
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ] (Y : Law μ)
local notation "ρ" => Measure.prod (volume : Measure Space) μ

def jump (k : Turn) (u : PhaseL2 μ) (z : Space × P) : ℝ := u (Y.phase k z) - u z

theorem weighted (δ : ℝ) (u : PhaseL2 μ) {w : Space × P → ℝ} (m : Measurable w)
    {C : ℝ} (b : ∀ z, ‖w z‖ ≤ C) (inv : ∀ k z, w (Y.phase k z) = w z) :
    (∀ k, Integrable (fun z => w z ^ 2 * Y.jump k u z ^ 2) ρ) ∧
    -(∫ z, w z ^ 2 * u z * Y.generator 2 δ u z ∂ρ) =
      1 / (12 * δ) * ∑ k, ∫ z, w z ^ 2 * Y.jump k u z ^ 2 ∂ρ := by
  have l : MemLp (fun z => w z * u z) 2 ρ :=
    (Lp.memLp u).of_le_mul (c := C)
      (m.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
      (ae_of_all _ fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (b z) (norm_nonneg _))
  let v : PhaseL2 μ := l.toLp _
  have e : ∀ᵐ z ∂ρ, v z = w z * u z := l.coeFn_toLp
  have shift : ∀ᵐ z ∂ρ, ∀ k, v (Y.phase k z) = w z * u (Y.phase k z) := by
    filter_upwards [ae_all_iff.mpr fun k => (Y.mp k).quasiMeasurePreserving.ae e] with z h k
    rw [h k,inv]
  have eq (k : Turn) : ∀ᵐ z ∂ρ,
      ⟪(Y.pull 2 k v - v) z,(Y.pull 2 k v - v) z⟫ = w z ^ 2 * Y.jump k u z ^ 2 := by
    filter_upwards [Lp.coeFn_sub (Y.pull 2 k v) v,Y.pull_ae 2 k v,e,shift] with z a d g f
    rw [Real.inner_apply,a,Pi.sub_apply,d,Function.comp_apply,f k,g,jump]
    ring
  refine ⟨fun k => (L2.integrable_inner (𝕜 := ℝ) _ _).congr (eq k),?_⟩
  have en (k : Turn) : ∫ z, w z ^ 2 * Y.jump k u z ^ 2 ∂ρ = ‖Y.pull 2 k v - v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (EventuallyEq.symm (eq k))
  simp_rw [en]
  rw [← Y.dissipation,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [Y.generator_ae 2 δ v,Y.generator_ae 2 δ u,e,shift] with z a d g f
  rw [Real.inner_apply,a,d,g]
  simp_rw [f,← Finset.mul_sum]
  ring

end Law

end PlasmaLean.Circular.Construction.Flow.Persist.RelJump
