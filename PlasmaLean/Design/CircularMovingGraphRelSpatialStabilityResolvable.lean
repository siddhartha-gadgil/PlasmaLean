/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityAcross

/-! # Absorbing the surface loss on every resolved region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


/-- At resolution L^{-1/4}, the surface-to-volume correction in the
occupied plasma is O(L^{-3/4}). The extra outer collar costs O(L^{-1/12}). -/
theorem resolvable (inner : (core v.R v.z).Nonempty) (M : ℝ) (pd : 0 < δ) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {W B : Set Space} {d D : ℝ} (q : Survey v W B d D Λ)
      {Z : Set Space}, Z ⊆ q.E →
      resolution (SI.light*Λ) * volume.real q.E ≤ volume.real Z →
      M*(SI.light*Λ)^2 ≤ δ*volume.real Z ∧
      volume.real (Z \ scaledOuter v (SI.light*Λ)) ≤ δ*volume.real Z := by
  have po : 0 < volume.real (core v.S v.w) :=
    ENNReal.toReal_pos (v.dom.oo.measure_pos volume (inner.mono v.dom.nested)).ne'
      (measure_lt_top_mono subset_closure v.dom.co.measure_lt_top).ne
  have scale : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp scale
  have decay := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/12)).comp scale
  filter_upwards [scale.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop (M/(δ*volume.real (core v.S v.w)))),
    decay.eventually (gt_mem_nhds pd)] with Λ h a b W B d D q Z sub size
  let L := SI.light*Λ
  have p : 0 < L := zero_lt_one.trans_le h
  have i := q.tested.cuts.outer
  rw [Dilation.volume_scale p v.dom.oo.measurableSet] at i
  have g : 0 < resolution L := Real.rpow_pos_of_pos p _
  have k : M ≤ L^(3/4:ℝ) * (δ*volume.real (core v.S v.w)) :=
    (div_le_iff₀ (mul_pos pd po)).mp a
  constructor
  · refine (mul_le_mul_of_nonneg_right k (sq_nonneg L)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left i.le g.le).trans size) pd.le)
    have eq : L^(3/4:ℝ) = resolution L * L := by
      rw [resolution,show (3/4:ℝ) = -(1/4)+1 by norm_num,Real.rpow_add p,Real.rpow_one]
    rw [eq]
    change _ ≤ δ*(resolution L*(L^3*_))
    exact le_of_eq (by ring)
  have n := q.tested.cuts
  have j : volume.real (q.E \ scaledOuter v L) ≤ L^(-(1/12):ℝ)*(resolution L*volume.real q.E) := by
    rw [measureReal_sdiff n.sub_O n.reg_O.op.measurableSet n.reg_E.bd.measure_lt_top.ne,
      ← mul_assoc,resolution,← Real.rpow_add p,show -(1/12:ℝ)+ -(1/4) = -(1/3) by norm_num]
    change volume.real q.E - volume.real (scaledOuter v L) ≤ Cuts.increment L * volume.real q.E
    have w : volume.real q.E = volume.real (scaledOuter v L)*(1+Cuts.increment L) := q.tested.volume_eq
    have y : volume.real (scaledOuter v L) < volume.real q.E := n.outer
    linarith only [w,mul_le_mul_of_nonneg_left y.le (increment_mem h).1.le]
  have t := measureReal_mono (μ:=volume) (sdiff_subset_sdiff sub (Subset.refl (scaledOuter v L)))
    (measure_ne_top_of_subset sdiff_subset n.reg_E.bd.measure_lt_top.ne)
  exact (t.trans j).trans (mul_le_mul b.le size (mul_nonneg g.le measureReal_nonneg) pd.le)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
