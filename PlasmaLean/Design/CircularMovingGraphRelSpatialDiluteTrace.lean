/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteBoundary

/-! # One physical boundary probe for every subinterval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {k T : ℝ} {D : Set Space}

/-- Test the physical current at the enlarged interface. The larger
tolerance factor for volume also covers the integrated flux. -/
theorem trace (p : 0 < k) (pk : 1 ≤ k) (m : MeasurableSet D)
    {v : ℝ → Space → Space} {w : PulseRate T} (b : Cuts.Trace D v w) :
    Cuts.Trace (region k D) (channel k k⁻¹ v) (clock k w) := by
  intro ε he
  obtain ⟨g,c,h,a,i,z,u,y⟩ := b (ε/k^3) (by positivity)
  refine ⟨g ∘ back k,c.comp (by unfold back; fun_prop),
    h.comp_homeomorph (Homeomorph.smulOfNeZero k⁻¹ (by positivity) : Space ≃ₜ Space),
    ?_,fun _ => i _,?_,?_,?_⟩
  · have d : tsupport (g ∘ back k) ⊆ back k ⁻¹' tsupport g :=
      closure_minimal (fun _ hx => subset_tsupport g hx)
        ((isClosed_tsupport g).preimage (by unfold back; fun_prop : Continuous (back k)))
    exact d.trans (preimage_mono a)
  · have eq := spatial p m (fun x => |1-g x|)
    rw [smul_eq_mul] at eq
    exact lt_of_eq_of_lt eq ((lt_div_iff₀' (by positivity : 0 < k^3)).mp z)
  · rw [funext (test_flux p c v)]
    simpa only [zero_mul,div_inv_eq_mul,mul_comm T k,inv_mul_eq_div] using
      (u.comp_mul_left (c:=k⁻¹)).const_mul k
  intro u hu a ha
  simp only [clock,test_flux p c,timed p,← mul_add,abs_mul,abs_of_pos (sq_pos_of_pos p)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ pk (show (2:ℕ) ≤ 3 by decide)) (abs_nonneg _))
    ((lt_div_iff₀' (by positivity : 0 < k^3)).mp (y _ (clock_time p hu) _ (clock_time p ha)))

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
