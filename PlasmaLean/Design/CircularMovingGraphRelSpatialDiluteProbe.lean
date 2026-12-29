/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutSIBalance
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDilutePerformance

/-! # A spacetime dilation for weak transport tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {k R t : ℝ} {W : Set Space}

def back (k : ℝ) (x : Space) := k⁻¹ • x

def region (k : ℝ) (W : Set Space) := back k ⁻¹' W

theorem region_eq (p : 0 < k) (W : Set Space) :
    region k W = (fun x : Space => k • x) '' W := by
  ext x
  exact ⟨fun h => ⟨back k x,h,smul_inv_smul₀ p.ne' _⟩,by
    rintro ⟨z,h,rfl⟩
    change k⁻¹ • k • z ∈ W
    rwa [inv_smul_smul₀ p.ne']⟩

def probe (k : ℝ) (a : Space → ℝ) := fun x => a (k • x)

theorem probe_scale (p : 0 < k) {a : Space → ℝ} (ca : ContDiff ℝ ∞ a)
    (ka : HasCompactSupport a) (wa : tsupport a ⊆ region k W) :
    ContDiff ℝ ∞ (probe k a) ∧ HasCompactSupport (probe k a) ∧
    tsupport (probe k a) ⊆ W ∧
    ∀ x, fderiv ℝ (probe k a) x = k • fderiv ℝ a (k • x) := by
  have c : Continuous (fun x : Space => k • x) := by fun_prop
  refine ⟨ca.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Space => k • x)),
    ka.comp_homeomorph (Homeomorph.smulOfNeZero k p.ne' : Space ≃ₜ Space),?_,?_⟩
  · have m : tsupport (probe k a) ⊆ (fun x : Space => k • x) ⁻¹' tsupport a :=
      closure_minimal (fun _ hx => subset_tsupport a hx) ((isClosed_tsupport a).preimage c)
    intro x hx
    have u : k⁻¹ • k • x ∈ W := wa (m hx)
    rwa [inv_smul_smul₀ p.ne'] at u
  intro x
  have d : fderiv ℝ (probe k a) x = _ :=
    ((ca.differentiable (by simp) (k • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul k)).fderiv
  rw [d]
  ext v
  simp

/-- The scalar multiplier depends on the channel. -/
def pull {G : Type} [SMul ℝ G] (k n : ℝ) (f : PhaseMoment.Field G) :
    PhaseMoment.Field G := fun t x p => n • f (t/k) (back k x) p

theorem back_meas (k : ℝ) : Measurable (back k) := by unfold back; fun_prop

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
