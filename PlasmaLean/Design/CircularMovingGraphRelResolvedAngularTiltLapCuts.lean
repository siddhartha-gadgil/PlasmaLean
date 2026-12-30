/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaledData

/-! # Scale invariant smooth cutoffs for inverse-cube angular weights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt


theorem cuts : ∃ D ≥ (0:ℝ), ∀ ρ > (0:ℝ), ∃ χ, Cut χ ρ D := by
  have sc : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (s-1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  let b := fun s : ℝ => Real.smoothTransition (s-1)
  have dc : Continuous (deriv b) := sc.continuous_deriv (by simp)
  obtain ⟨C,bc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (dc.continuousOn (s:=Icc (0:ℝ) 2))
  have pos : 0 ≤ C := (norm_nonneg _).trans (bc 0 ⟨le_rfl, by norm_num⟩)
  refine ⟨2*C,by positivity,?_⟩
  intro ρ p
  refine ⟨fun s => b (s/ρ),p,sc.comp (contDiff_id.div_const ρ),?_,?_,?_,?_⟩
  · exact fun s => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · intro s a
    exact Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_le_one p).mpr a))
  · intro s a
    apply Real.smoothTransition.one_of_one_le
    linarith [(le_div_iff₀ p).mpr a]
  · intro s a
    by_cases h : s ≤ 2*ρ
    · have z : s/ρ ∈ Icc (0:ℝ) 2 :=
        ⟨by positivity,(div_le_iff₀ p).mpr h⟩
      have k : DifferentiableAt ℝ b (s/ρ) :=
        (sc.differentiable (by simp)) _
      have e := k.hasDerivAt.comp s ((hasDerivAt_id' s).div_const ρ)
      change HasDerivAt (fun u => b (u/ρ)) _ s at e
      rw [e.deriv,abs_mul,abs_of_pos (show 0 < 1/ρ by positivity)]
      calc
        _ = s/ρ * ‖deriv b (s/ρ)‖ := by rw [Real.norm_eq_abs]; ring
        _ ≤ _ := mul_le_mul z.2 (bc _ z) (norm_nonneg _) (by norm_num)
    · have E : (fun s => b (s/ρ)) =ᶠ[𝓝 s] fun _ => (1:ℝ) := by
        filter_upwards [lt_mem_nhds (lt_of_not_ge h)] with u a
        apply Real.smoothTransition.one_of_one_le
        linarith [(le_div_iff₀ p).mpr a.le]
      rw [E.deriv_eq,deriv_const',abs_zero,mul_zero]
      positivity

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
