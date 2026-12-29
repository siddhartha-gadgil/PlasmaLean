/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTest

/-! # Lorentz transport on a smooth phase profile -/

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

variable {F G : Phase → ℝ} {e R A B : ℝ} {D H I : Space → Space}


def drift (e : ℝ) (D H : Space → Space) (z : Phase) : Point :=
  let v := Average.V (masses z.2.1) z.2.2
  (v, charges e z.2.1 • (D z.1 + Fields.cross v (H z.1)))

def advect (e : ℝ) (D H : Space → Space) (F : Phase → ℝ) (z : Phase) :=
  derivative F z (drift e D H z)

theorem drift_continuous (e : ℝ) (d : Continuous D) (h : Continuous H) :
    Continuous (drift e D H) := by
  have m : Continuous (fun z : Fin 6 × Space × Space => drift e D H (z.2.1,z.1,z.2.2)) := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    have c := (Average.V_smooth (masses_pos i)).continuous.comp
      (continuous_snd (X:=Space) (Y:=Space))
    exact c.prodMk ((continuous_const (y:=charges e i)).smul ((d.comp continuous_fst).add
      (continuous_cross.comp (c.prodMk (h.comp continuous_fst)))))
  exact m.comp (show Continuous (fun z : Phase => (z.2.1,z.1,z.2.2)) by fun_prop)

theorem TestProfile.advect_cont (a : TestProfile F) (e : ℝ) (d : Continuous D)
    (h : Continuous H) : Continuous (advect e D H F) :=
  a.derivative_cont.clm_apply (drift_continuous e d h)

theorem TestProfile.advect_compact (a : TestProfile F) (e : ℝ) (D H : Space → Space) :
    HasCompactSupport (advect e D H F) := by
  refine a.derivative_compact.mono ?_
  intro z hz
  by_contra m
  exact hz (by rw [advect,not_ne_iff.mp m];rfl)

theorem TestProfile.advect_mem (a : TestProfile F) (e : ℝ) (d : Continuous D)
    (h : Continuous H) : MemLp (advect e D H F) 2 ν :=
  (a.advect_cont e d h).memLp_of_hasCompactSupport (a.advect_compact e D H)

theorem drift_change (e : ℝ) (D H I : Space → Space) (z : Phase) :
    ‖drift e D H z - drift e 0 I z‖ ≤ ‖charges e‖ * (‖D z.1‖ + ‖H z.1-I z.1‖) := by
  let v := Average.V (masses z.2.1) z.2.2
  change ‖(v,charges e z.2.1 • (D z.1 + Fields.cross v (H z.1))) -
      (v,charges e z.2.1 • (0 + Fields.cross v (I z.1)))‖ ≤ _
  rw [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
    ← smul_sub,zero_add,add_sub_assoc,← Fields.cross_sub_right,norm_smul]
  refine mul_le_mul (norm_le_pi_norm _ _) ?_ (norm_nonneg _) (norm_nonneg _)
  exact (norm_add_le ..).trans <| add_le_add le_rfl <| (norm_cross_le ..).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Average.V_bound (masses_pos _) _))

theorem advect_change (e : ℝ) (D H I : Space → Space) (z : Phase)
    (b : ‖derivative F z‖ ≤ B) :
    |(advect e D H F - advect e 0 I F) z| ≤
      (B*‖charges e‖) * (‖D z.1‖ + ‖H z.1-I z.1‖) := by
  rw [Pi.sub_apply,advect,advect,← map_sub,← Real.norm_eq_abs,mul_assoc]
  exact ((derivative F z).le_opNorm _).trans
    (mul_le_mul b (drift_change ..) (norm_nonneg _) ((norm_nonneg _).trans b))

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
