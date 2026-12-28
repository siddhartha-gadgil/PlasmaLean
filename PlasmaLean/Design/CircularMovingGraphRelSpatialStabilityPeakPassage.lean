/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakDisplacement

/-! # Cone averages for the common bulk majorant -/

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

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}


def alongRay (K : Space → ℝ) (F : Space × ℝ → ℝ) (t : ℝ) (w : Ray) (s : ℝ) :=
  sensor K F ((t-s) • (w:Space)) s

def spread (K : Space → ℝ) (F : Space × ℝ → ℝ) (t : ℝ) :=
  ∫ w : Ray, ∫ s in (0:ℝ)..t, alongRay K F t w s ∂volume ∂sphereLaw

theorem Control.sensor_le (a : Control F X) (i : Integrable K) (x : Space) (s : ℝ) :
    ‖sensor K F x s‖ ≤ (∫ z, |K z|) * X := by
  refine (norm_integral_le_of_norm_le ((i.abs.comp_sub_right x).mul_const X) ?_).trans_eq ?_
  · filter_upwards with z
    rw [norm_mul,Real.norm_of_nonneg (abs_nonneg _),Real.norm_of_nonneg (a.bound _).1]
    exact mul_le_mul_of_nonneg_left (a.bound _).2 (abs_nonneg _)
  rw [integral_mul_const,integral_sub_right_eq_self (fun z => |K z|)]

theorem Control.along (a : Control F X) (j : Continuous K) (i : Integrable K)
    (t : ℝ) (w : Ray) : IntervalIntegrable (alongRay K F t w) volume 0 t := by
  apply (intervalIntegrable_iff).mpr
  have : IsFiniteMeasure (volume.restrict (uIoc 0 t)) := by unfold uIoc; infer_instance
  refine Integrable.of_bound ?_ ((∫ z, |K z|) * X) ?_
  · have h : Measurable (Function.uncurry (fun s x =>
        |K (x - (t-s) • (w:Space))| * F (x,s))) :=
      (j.measurable.comp (by fun_prop)).norm.mul (a.meas.comp measurable_swap)
    exact (h.stronglyMeasurable.integral_prod_right (ν:=volume)).aestronglyMeasurable
  filter_upwards with s
  exact a.sensor_le i _ _

theorem Control.cones (a : Control F X) (i : Integrable K) (pt : 0 ≤ t) :
    Integrable (fun w : Ray => ∫ s in (0:ℝ)..t, alongRay K F t w s) sphereLaw ∧
    spread K F t = ∫ x : Space, |K x| * lateral F (x,t) := by
  let G := fun z : (Ray × ℝ) × Space => |K z.2| * F (follow z.2 t z.1)
  have h : Integrable G ((coneTime t).prod volume) := by
    have d : Measurable (fun z : (Ray × ℝ) × Space => F (follow z.2 t z.1)) :=
      a.meas.comp (show Measurable (fun z : (Ray × ℝ) × Space => follow z.2 t z.1) by
        unfold follow; fun_prop)
    refine ((i.abs.mul_const X).comp_snd (coneTime t)).mono'
      ((i.abs.comp_snd (coneTime t)).aestronglyMeasurable.mul d.aestronglyMeasurable) ?_
    filter_upwards with z
    unfold G
    rw [norm_mul,Real.norm_eq_abs,abs_abs,Real.norm_of_nonneg (a.bound _).1]
    exact mul_le_mul_of_nonneg_left (a.bound _).2 (abs_nonneg _)
  have e (w : Ray) : (∫ s in (0:ℝ)..t, alongRay K F t w s) =
      ∫ s in Ioc (0:ℝ) t, ∫ x, G ((w,s),x) := by
    rw [intervalIntegral.integral_of_le pt]
    apply integral_congr_ae
    filter_upwards with s
    rw [alongRay,sensor,← integral_add_right_eq_self _ ((t-s) • (w:Space))]
    simp only [add_sub_cancel_right]
    rfl
  refine ⟨h.integral_prod_left.integral_prod_left.congr
    (ae_of_all _ (fun w => (e w).symm)),?_⟩
  have q := integral_integral_swap (f:=fun z x => |K x| * F (follow x t z)) h
  simp_rw [integral_const_mul] at q
  refine Eq.trans ?_ q
  rw [integral_prod _ h.integral_prod_left]
  exact integral_congr_ae (ae_of_all _ e)

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
