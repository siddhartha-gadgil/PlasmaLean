/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonGlue

/-! # Bounded cone box for the assembled field discrepancy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Common
open Column Column.Sheet Column.Change.Wedge Rotate Rel.Kernel.Local.Reaction
open Transport

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e M P D Z L d par angle H l r₀)
    {S B t C R ρ : ℝ} {U : Spacetime → Values} {A : Set Space}
    {g W : SpaceSlots} {b : Space} {m : Fin 6 → Remove.Domain → ℝ} {f : Cone.Box}
    {Y : Space → MaxwellGroup.Fiber} {H₀ : Space → Space}

open Column.Change

def ceiling (e M P D T : ℝ) (par : Parameters) (B : ℝ) :=
  |(‖Transport.electric‖ + ‖Transport.magnetic‖) * B + 2 * (D + drivenEnvelope e M P D T par)|

theorem gap_bound {x : Spacetime} (h : x.fst ∈ Icc 0 T) (m : ‖U x‖ ≤ B) :
    fieldGap c r U x ≤ ceiling e M P D T par B := by
  obtain ⟨i,j⟩ := signal_bound r x.fst h (c.axial x.snd)
  refine le_trans ?_ (le_abs_self _)
  apply (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans
  simp only [Coordinates.vector,LinearIsometryEquiv.norm_map]
  have l := (Transport.electric.le_opNorm (U x)).trans
    (mul_le_mul_of_nonneg_left m (norm_nonneg _))
  have k := (Transport.magnetic.le_opNorm (U x)).trans
    (mul_le_mul_of_nonneg_left m (norm_nonneg _))
  linarith

def lookup (s z : ℝ) (x : Cone.Tangent) := WithLp.toLp 2 (s,c.point x z)

theorem lookup_meas : Measurable (fun p : ℝ × ℝ × Cone.Tangent => lookup c p.1 p.2.1 p.2.2) := by
  have m : Measurable (fun p : ℝ × ℝ × Cone.Tangent => c.point p.2.2 p.2.1) :=
    c.frame.symm.measurable.comp (measurable_snd.snd.prodMk measurable_snd.fst)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.continuous.measurable.comp
    (measurable_fst.prodMk m)

def box (B : ℝ) (m : Measurable U) : Cone.Box where
  val s z x := if |z| < s then
    min (fieldGap c r U (lookup c s z x)) (ceiling e M P D T par B) else 0
  bound := ceiling e M P D T par B
  nonneg s z x := by
    split
    · exact le_min (gap_nonneg c r _ _) (abs_nonneg _)
    exact le_rfl
  le s z x := by
    split
    · exact min_le_right _ _
    exact abs_nonneg _
  meas := Measurable.ite
    (measurableSet_lt (continuous_snd.fst.abs.measurable) measurable_fst)
    (((gap_meas c r m).comp (lookup_meas c)).min measurable_const) measurable_const

theorem wedge (B : ℝ) (h : Measurable U) : (box c r B h).Wedge T := by
  filter_upwards with t
  filter_upwards with z e
  exact ae_of_all _ fun x => by simp [box,e.not_gt]

theorem value (B : ℝ) (m : Measurable U) (x : Spacetime) :
    lift c (box c r B m) x =
      if |c.axial x.snd| < x.fst then min (fieldGap c r U x) (ceiling e M P D T par B) else 0 := by
  have q : lookup c x.fst (c.axial x.snd) (lateral (c.O (x.snd-c.origin))) = x := by
    rw [lookup,Coordinates.point,Coordinates.axial,stack_lateral,
      LinearIsometryEquiv.symm_apply_apply,sub_add_cancel]
    rfl
  change (if |c.axial x.snd| < x.fst then
    min (fieldGap c r U (lookup c x.fst (c.axial x.snd) (lateral (c.O (x.snd-c.origin)))))
      (ceiling e M P D T par B) else 0) = _
  rw [q]

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
