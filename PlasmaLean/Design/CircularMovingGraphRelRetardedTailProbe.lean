/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailSource

/-! # The high momentum density averaged against a spatial test -/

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

namespace Tail

variable {K : Space → ℝ}

def probe (A : ℝ) (f : Total) (K : Space → ℝ) (a : Space) :=
  ∫ x, |K (x-a)| * mass A f x

theorem probe_nonneg (A : ℝ) (f : Total) (K : Space → ℝ) (a : Space) :
    0 ≤ probe A f K a :=
  integral_nonneg (fun x => mul_nonneg (abs_nonneg _) (mass_nonneg A f x))

theorem probe_int (ck : Continuous K) (hk : HasCompactSupport K)
    (A : ℝ) (g : Total) (a : Space) :
    Integrable (fun x => |K (x-a)| * mass A g x) := by
  obtain ⟨R,b⟩ := hk.exists_bound_of_continuous ck
  refine ((mass_int A g).const_mul R).mono'
    (((ck.comp (continuous_id.sub continuous_const)).abs.measurable.mul
      (mass_meas A g)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,Real.norm_of_nonneg (mass_nonneg ..),Real.norm_eq_abs,abs_abs]
  exact mul_le_mul_of_nonneg_right (b _) (mass_nonneg ..)

theorem probe_eq (ck : Continuous K) (hk : HasCompactSupport K)
    (A : ℝ) (g : Total) (a : Space) :
    probe A g K a =
      ∫ z in (univ : Set Space) ×ˢ (allSlots A)ᶜ, |K (z.1-a)| * |g z| ∂Species.ν := by
  obtain ⟨R,b⟩ := hk.exists_bound_of_continuous ck
  have i : Integrable (fun z : Phase => |K (z.1-a)| * |g z|) ν := by
    refine (((L1.integrable_coeFn g).abs).const_mul R).mono'
      (((ck.comp (continuous_fst.sub continuous_const)).abs.measurable.mul
        (continuous_abs.measurable.comp (Lp.stronglyMeasurable g).measurable)).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs,abs_abs]
    exact mul_le_mul_of_nonneg_right (b _) (abs_nonneg _)
  have ii := i.integrableOn (s := (univ : Set Space) ×ˢ (allSlots A)ᶜ)
  rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at ii
  rw [← Measure.prod_restrict,Measure.restrict_univ,integral_prod _ ii]
  simp only [probe,mass,integral_const_mul]

end Tail
end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
