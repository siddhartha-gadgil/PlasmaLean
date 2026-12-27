/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensor

/-! # Support and regularity of tensor tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal
open Cone Kernel.Local.Reaction Planar

namespace Column
variable {ψ : ℝ × Space → ℝ} {f : Species.Momentum → ℝ}

theorem tensor_smooth (h : Kinetic.Probe f) {n : ℕ∞ω} (l : n ≤ ∞)
    (c : ContDiff ℝ n ψ) (i : Fin 6) : ContDiff ℝ n (tensor ψ f i) :=
  (c.comp (contDiff_fst.prodMk contDiff_snd.fst)).mul
    (((h i).1.of_le l).comp contDiff_snd.snd)

theorem tensor_test (h : Kinetic.Probe f) (c : Continuous ψ) (k : HasCompactSupport ψ) :
    Pulse.Test (tensor ψ f) := by
  refine ⟨fun i => (c.comp (continuous_fst.prodMk continuous_snd.fst)).mul
    ((h i).1.continuous.comp continuous_snd.snd),fun i => ?_⟩
  have w : Continuous (fun z : (ℝ × Space) × Space => (z.1.1,z.1.2,z.2)) := by fun_prop
  apply HasCompactSupport.intro ((k.prod (h i).2).image w)
  intro z hz
  by_contra a
  exact hz ⟨((z.1,z.2.1),z.2.2),⟨subset_tsupport ψ (left_ne_zero_of_mul a),
    subset_tsupport _ (right_ne_zero_of_mul a)⟩,rfl⟩

theorem tensor_terminal {T : ℝ} (h : ∀ x, ψ (T,x) = 0) (i : Fin 6) (x p : Space) :
    tensor ψ f i (T,x,p) = 0 := by simp [tensor,h]

theorem tensor_window {b : Space} {r : ℝ}
    (k : ∀ z ∈ tsupport ψ, z.2 ∈ ball b r) :
    Pulse.Transport.Windowed (tensor ψ f) b r := by
  intro i t x y h
  have c : Continuous (fun z : ℝ × Point => (z.1,z.2.1)) := by fun_prop
  have sub : tsupport (tensor ψ f i) ⊆ (fun z : ℝ × Point => (z.1,z.2.1)) ⁻¹' tsupport ψ := by
    apply closure_minimal _ ((isClosed_tsupport ψ).preimage c)
    intro z hz
    exact subset_tsupport ψ (left_ne_zero_of_mul hz)
  apply image_eq_zero_of_notMem_tsupport
  intro a
  exact h (k (t,x) (sub (tsupport_fderiv_subset ℝ a)))

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
