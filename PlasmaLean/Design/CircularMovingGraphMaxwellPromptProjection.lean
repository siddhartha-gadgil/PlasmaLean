/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptPulse
public import PlasmaLean.Design.CircularMovingGraphRelSpatialObstructionReal

/-! # From the field projections to real energy integrals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt

open Bath.Burn.Rel.Flight
open Bath.Burn.Rel.Flight.Species (readE readB)

theorem norm_integral (Z : State) :
    ‖Z‖ ^ 2 = ∫ z, ‖Z z‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ) Z,L2.inner_def,← integral_re (L2.integrable_inner _ _)]
  simp_rw [inner_self_eq_norm_sq]

theorem electric_integral {Z : State} (p : RealState Z) :
    ‖electric Z‖ ^ 2 = ∫ z, ‖readE (Z z)‖ ^ 2 := by
  rw [norm_integral]
  apply integral_congr_ae
  unfold electric
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (Z + reverse Z),
    Lp.coeFn_add Z (reverse Z),reverse_ae Z,p] with z a b c d
  rw [a,Pi.smul_apply,b,Pi.add_apply,c]
  have e : (1/2:ℝ) • (Z z + parity (Z z)) = Species.electric (readE (Z z)) := by
    ext l
    fin_cases l <;> apply Complex.ext <;> simp [parity,Species.electric,readE,d] <;> ring
  rw [e,← inner_self_eq_norm_sq (𝕜:=ℂ),← real_inner_self_eq_norm_sq]
  have h (x y : Space) : (inner ℂ (Species.electric x) (Species.electric y)).re = ⟪x,y⟫ := by
    simp [Species.electric,PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]
  exact h _ _

theorem induction_integral {Z : State} (p : RealState Z) :
    ‖induction Z‖ ^ 2 = ∫ z, ‖readB (Z z)‖ ^ 2 := by
  rw [norm_integral]
  apply integral_congr_ae
  unfold induction
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (Z - reverse Z),
    Lp.coeFn_sub Z (reverse Z),reverse_ae Z,p] with z a b c d
  rw [a,Pi.smul_apply,b,Pi.sub_apply,c]
  have e : (1/2:ℝ) • (Z z - parity (Z z)) = magnetic (readB (Z z)) := by
    ext l
    fin_cases l <;> apply Complex.ext <;> simp [parity,magnetic,readB,d] <;> ring
  rw [e,← inner_self_eq_norm_sq (𝕜:=ℂ),pair_mag,← real_inner_self_eq_norm_sq]
  exact Complex.ofReal_re _


end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
