/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryElectric
public import PlasmaLean.Design.CircularMovingGraphRelOperationSI
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMeasure
public import PlasmaLean.Design.CircularMovingGraphRelSpatialSystem

/-! # Charge carried by the four thermal populations and fast helium -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open GraphMetric.Cuts Sample
namespace Every

variable {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {L R M e t D : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    {u : ℝ → Space → Cell} {a : Space → ℝ}
open Spatial
variable {W : Set Space} {s : SI.System W} {ε K : ℝ}

theorem net_cont (e : ℝ) : Continuous (net e) :=
  (integralTest_lip (φ:=fun y => charges e y.1)
    ((measurable_of_countable (charges e)).comp measurable_fst)
    (norm_nonneg (charges e)) (fun y => norm_le_pi_norm _ y.1)).continuous

theorem net_eq (v : Cell) (e : ℝ) :
    net e v = e * (rawCount v 0 + rawCount v 1 - rawCount v 2 +
      2 * (rawCount v 3 + rawCount v 4)) := by
  have h : Integrable (fun y => v y * charges e y.1) Species.μ :=
    (L1.integrable_coeFn v).mul_bdd
      (((measurable_of_countable (charges e)).comp measurable_fst).aestronglyMeasurable)
      (ae_of_all _ fun y => norm_le_pi_norm _ y.1)
  rw [net,integral_prod _ h,integral_count]
  simp only [integral_mul_const,rawCount,Fin.sum_univ_succ]
  simp [charges]
  ring

theorem si_charge (d : Spatial.Thermal s b P u) :
    (Operation.input s b P u).state.charge =
      fun t x => (1.602176634e-19 * 10^20) * net 1 (u t (Spatial.back x)) := by
  funext t x
  change 1.602176634e-19 * ((s.u 0).number t x + (s.u 1).number t x -
    (s.u 2).number t x + 2 * ((s.u 3).number t x + Operation.fast u t x)) = _
  simp only [Operation.number d,Operation.fast,Operation.restore,net_eq,Spatial.back]
  change 1.602176634e-19 * (10^20 * rawCount (u t (Spatial.back x)) 0 +
      10^20 * rawCount (u t (Spatial.back x)) 1 - 10^20 * rawCount (u t (Spatial.back x)) 2 +
      2 * (10^20 * rawCount (u t (Spatial.back x)) 3 + 10^20 * rawCount (u t (Spatial.back x)) 4)) =
    (1.602176634e-19 * 10^20) * (1 * (rawCount (u t (Spatial.back x)) 0 +
      rawCount (u t (Spatial.back x)) 1 - rawCount (u t (Spatial.back x)) 2 +
      2 * (rawCount (u t (Spatial.back x)) 3 + rawCount (u t (Spatial.back x)) 4)))
  ring

theorem si_density (d : Spatial.Thermal s b P u)
    (p : Traces b P masses (charges e) rate 10 L R M g x₀ U H J u) (t : ℝ) :
    Measurable ((Operation.input s b P u).state.charge t) ∧
      ∃ C, ∀ᵐ x ∂volume.restrict W, ‖(Operation.input s b P u).state.charge t x‖ ≤ C := by
  rw [si_charge d]
  refine ⟨measurable_const.mul ?_,‖(1.602176634e-19 * 10^20:ℝ)‖ *
    (Species.μ.real (allSlots L) * (M*‖charges 1‖)),?_⟩
  · exact ((net_cont 1).comp_stronglyMeasurable
      (p.meas.comp_measurable (measurable_const.prodMk back_meas))).measurable
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (integralTest_bound (φ:=fun y => charges 1 y.1)
    (p.box t (Spatial.back x)) (p.support t (Spatial.back x)) (fun y _ => norm_le_pi_norm _ y.1)) (norm_nonneg _)

end Every
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
