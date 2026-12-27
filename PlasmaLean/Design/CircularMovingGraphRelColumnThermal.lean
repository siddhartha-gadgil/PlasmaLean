/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCellPacket

/-! # Compact extensions of the thermal controller -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal
open Rel.Kernel Rel.Kernel.Local

namespace Column
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

def thermalTime (t : ℝ) := smoothTransition (t+2) * smoothTransition (12-t)

theorem thermalTime_smooth : ContDiff ℝ 1 thermalTime :=
  (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem thermalTime_one {t : ℝ} (h : t ∈ Icc 0 10) :
    thermalTime =ᶠ[𝓝 t] fun _ => 1 := by
  filter_upwards [Ioo_mem_nhds (show -1 < t by linarith [h.1])
    (show t < 11 by linarith [h.2])] with s hs
  rw [thermalTime,smoothTransition.one_of_one_le (by linarith [hs.1] : 1 ≤ s + 2),
    smoothTransition.one_of_one_le (by linarith [hs.2] : 1 ≤ 12-s),mul_one]

theorem thermalTime_compact : HasCompactSupport thermalTime := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=(-2:ℝ)) (b:=12))
  intro t h
  rw [mem_Icc,not_and_or] at h
  rcases h with l|r
  · rw [thermalTime,smoothTransition.zero_of_nonpos (by linarith : t+2 ≤ 0),zero_mul]
  rw [thermalTime,smoothTransition.zero_of_nonpos (by linarith : 12-t ≤ 0),mul_zero]

def extendRate (g : ℝ → ℝ) (s : ℝ) := g (Set.projIcc 0 10 (by norm_num) s)

def primitive (f g : ℝ → ℝ) (t : ℝ) :=
  f 0 + ∫ s in (0:ℝ)..t, extendRate g s

variable {f g : ℝ → ℝ}

theorem rate_cont (c : ContinuousOn g (Icc 0 10)) : Continuous (extendRate g) :=
  c.comp_continuous (by fun_prop) (fun s => (projIcc 0 10 (by norm_num) s).property)

theorem primitive_deriv (c : ContinuousOn g (Icc 0 10)) (t : ℝ) :
    HasDerivAt (primitive f g) (extendRate g t) t := by
  have m := rate_cont c
  exact (intervalIntegral.integral_hasDerivAt_right (m.intervalIntegrable 0 t)
    m.aestronglyMeasurable.stronglyMeasurableAtFilter m.continuousAt).const_add _

theorem primitive_smooth (c : ContinuousOn g (Icc 0 10)) : ContDiff ℝ 1 (primitive f g) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (primitive_deriv c t).differentiableAt,?_⟩
  rw [show deriv (primitive f g) = extendRate g from funext fun t => (primitive_deriv c t).deriv]
  exact rate_cont c

theorem primitive_eq (c : ContinuousOn g (Icc 0 10))
    (d : ∀ t ∈ Icc 0 10, HasDerivAt f (g t) t) {t : ℝ} (h : t ∈ Icc 0 10) :
    primitive f g t = f t := by
  unfold primitive
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f) _ ((rate_cont c).intervalIntegrable _ _)]
  · ring
  intro s hs
  rw [uIcc_of_le h.1] at hs
  have k := Icc_subset_Icc_right h.2 hs
  simpa [extendRate,projIcc_of_mem _ k] using d s k

theorem transfer_cont (c : Control) : ContinuousOn c.transfer (Icc 0 10) :=
  continuousOn_const.mul fun t ht => (c.s.df t ht).continuousAt.continuousWithinAt

theorem G_cont (c : Control) : ContinuousOn c.G (Icc 0 10) :=
  ((c.r.cL.sub c.r.cU).add (continuousOn_const.mul
    (fun t ht => (c.s.dw t ht).continuousAt.continuousWithinAt))).sub
      (continuousOn_const.mul (transfer_cont c))

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
