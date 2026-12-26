/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothMultiplier
public import PlasmaLean.Design.CircularMovingAlgebraConvolution

/-! # Weighted convolution of Fourier coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Filter Topology


open CoilControl CoilControl.SmoothBoundary

variable {s : ℕ}

/-- Closure of the trace space under multiplication by any of its own members. -/
theorem synthesis_preserves (hs : 4 ≤ s) (x : ScalarModes) :
    Preserves s (synthesis s x) := by
  intro y
  have cx := synthesis_continuous hs x
  have cy := synthesis_continuous hs y
  have px := synthesis_periodic (s := s) x
  have py := synthesis_periodic (s := s) y
  have pp : Periodic (synthesis s x * synthesis s y) := by
    constructor <;> intro a b <;> simp [px.first,py.first,px.second,py.second]
  have h := (synthesis_iff_complex hs (cx.mul cy) pp).mpr
  simp_rw [loadCoeff_product hs x cy py] at h
  obtain ⟨w,e⟩ := h (algebra_convolution_four hs (loadCoeff_synthesis_summable hs x)
    (loadCoeff_synthesis_summable hs y))
  exact ⟨w,fun q => congrFun e q⟩

/-- Apply closed graph first to each multiplier, then to the linear assignment
of the multiplier to its operator. Evaluation at each point detects both limits. -/
theorem spectral_mul_exists (hs : 4 ≤ s) :
    ∃ M : ScalarModes →L[ℝ] ScalarModes →L[ℝ] ScalarModes,
      ∀ x y q, evaluate hs q (M x y) = evaluate hs q x * evaluate hs q y := by
  have faith (y : ScalarModes) (h : ∀ q, evaluate hs q y = 0) : y = 0 :=
    values_faithful hs y (funext h)
  choose T ht using fun x => row_multiplier (evaluate hs) faith
    (fun q => evaluate hs q x) (synthesis_preserves hs x)
  have ext (u v : ScalarModes) (e : ∀ q, evaluate hs q u = evaluate hs q v) : u = v :=
    synthesis_injective hs (funext e)
  let M : ScalarModes →ₗ[ℝ] ScalarModes →L[ℝ] ScalarModes :=
    { toFun := T
      map_add' := fun x y => by
        apply ContinuousLinearMap.ext
        intro z
        apply ext
        intro q
        rw [add_apply,map_add,ht,ht,ht,map_add,add_mul]
      map_smul' := fun c x => by
        apply ContinuousLinearMap.ext
        intro z
        apply ext
        intro q
        simp only [RingHom.id_apply,smul_apply,map_smul,ht,smul_eq_mul,mul_assoc] }
  have hm (x y q) : evaluate hs q (M x y) = evaluate hs q x * evaluate hs q y := ht x y q
  have c : Continuous M := by
    apply M.continuous_of_seq_closed_graph
    intro u x A hx hA
    apply ContinuousLinearMap.ext
    intro y
    apply ext
    intro q
    rw [hm]
    have ev : Continuous (fun B : ScalarModes →L[ℝ] ScalarModes => evaluate hs q (B y)) :=
      (evaluate hs q).continuous.comp (continuous_id.clm_apply continuous_const)
    apply tendsto_nhds_unique (ev.continuousAt.tendsto.comp hA)
    simp only [Function.comp_def,hm]
    exact ((evaluate hs q).continuous.continuousAt.tendsto.comp hx).mul_const _
  exact ⟨⟨M,c⟩,hm⟩

/-- Continuous bilinear multiplication in normalized coordinates. -/
def spectral_mul (hs : 4 ≤ s) : ScalarModes →L[ℝ] ScalarModes →L[ℝ] ScalarModes :=
  (spectral_mul_exists hs).choose

theorem spectral_mul_apply (hs : 4 ≤ s) (x y : ScalarModes) (q : Plane) :
    evaluate hs q (spectral_mul hs x y) = evaluate hs q x * evaluate hs q y :=
  (spectral_mul_exists hs).choose_spec x y q

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
