/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureFieldCap

/-! # Unit-ball Maxwell bounds, including balls meeting the pressure layers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


variable (g : Benchmark v s P 10 L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e 10 p P P₀ R N Q L s rate a.data.total 10)
open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}


namespace FieldCost

def shell (C e M L : ℝ) :=
  let k := Real.sqrt (volume.real (ball (0:Space) 11))
  k*C + 10*(k*(cellCap M L * ‖charges e‖)) + k*C

theorem bound {C₀ : ℝ} (cap : Bounds v.v v.H C₀) (tr : Trace a m U) (h₀ : 0 ≤ P.A+10*N)
    (b : Space) {t : ℝ} (ht : t ∈ Icc 0 10) :
    ‖localization b 1 (history a m t - field v pw pl)‖ ≤ shell C₀ e (P.A+10*N) L := by
  let f := field v pw pl
  let g (s : ℝ) := -m.J s
  let k := Real.sqrt (volume.real (ball b 11))
  let D := cellCap (P.A+10*N) L * ‖charges e‖
  have d : 0 ≤ D := mul_nonneg (mul_nonneg measureReal_nonneg h₀) (norm_nonneg _)
  have i : IntervalIntegrable g volume 0 t := m.whole.timeInt.neg.intervalIntegrable
  have z : (∫ s in (0:ℝ)..t, ‖localization b (11-s) (g s)‖) ≤ 10*(k*D) := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine le_trans (b:=∫ _ in Ioc (0:ℝ) t, k*D) ?_ ?_
    · refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
        (localized_int b 11 i)) (integrableOn_const measure_Ioc_lt_top.ne) ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)
        (source_cap a m tr),ae_restrict_mem measurableSet_Ioc] with s j h
      exact CapLocal.local_cap b (sub_le_self _ h.1.le) d (j.mono fun _ e => e.1)
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht.1,sub_zero]
    exact mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (Real.sqrt_nonneg _) d)
  have l : ‖localization b 11 f‖ ≤ k*C₀ :=
    CapLocal.local_cap b le_rfl cap.pos (initial_bound cap pw pl)
  have n := (WaveZone.smaller b (show 1 ≤ 11-t by linarith [ht.2]) _).trans
    (finite_speed_forced b 11 f ht.1 i)
  rw [map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (n.trans (add_le_add l z))
    ((WaveZone.smaller b (by norm_num : (1:ℝ) ≤ 11) _).trans l)).trans_eq ?_)
  unfold k shell D
  rw [Measure.addHaar_real_ball volume b (by norm_num : (0:ℝ) ≤ 11),
    Measure.addHaar_real_ball volume 0 (by norm_num : (0:ℝ) ≤ 11)]

end FieldCost

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
