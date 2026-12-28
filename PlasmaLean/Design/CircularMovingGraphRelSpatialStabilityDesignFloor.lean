/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityWatts

/-! # A uniform lower design density for arbitrary measured labels -/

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

open Burn.Operating

def lowerCount (v : TraceVacuum l j A₀ B₀ D₀ E₀) := 9*10^19*volume.real (core v.S v.w)

theorem lowerCount_pos (inner : (core v.R v.z).Nonempty) : 0 < lowerCount v :=
  mul_pos (by norm_num) (ENNReal.toReal_pos
    (v.dom.oo.measure_pos volume (inner.mono v.dom.nested)).ne'
    (measure_lt_top_mono subset_closure v.dom.co.measure_lt_top).ne)

theorem Survey.volume_floor (q : Survey v W B d D Λ)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    9*10^19 * volume.real (q.Z z) ≤ q.tested.cuts.geometry.count z := by
  have n := q.tested.cuts
  have w := (n.reg z hz).bd
  have i : IntegrableOn (fun _ => (9:ℝ)*10^19) (q.Z z) :=
    integrableOn_const w.measure_lt_top.ne
  have h : (∫ _x in q.Z z, (9:ℝ)*10^19) ≤
      ∫ x in q.Z z, nominal (scaledInner v (SI.light*Λ)) 1 1 x := by
    apply integral_mono_ae i (nominal_int n.reg_A.op.measurableSet w.measure_lt_top.ne)
    exact ae_of_all _ fun x => by unfold nominal Set.piecewise; split <;> norm_num
  rw [n.nominal_integral hz,setIntegral_const,smul_eq_mul,mul_one,mul_one,mul_comm] at h
  exact h

theorem Survey.occupied_floor (q : Survey v W B d D Λ) (pl : 0 < Λ) :
    (SI.light*Λ)^3*lowerCount v ≤ q.tested.cuts.geometry.count q.ρ := by
  have h := q.volume_floor q.tested.cuts.occupied_cut
  have y : q.Z (occupied (scaledOuter v (SI.light*Λ)) q.E) = scaledOuter v (SI.light*Λ) :=
    q.tested.cuts.second
  rw [y,Dilation.volume_scale (mul_pos Spatial.light_pos pl) v.dom.oo.measurableSet] at h
  exact (le_of_eq (by unfold lowerCount; ring)).trans h

theorem Survey.threshold (q : Survey v W B d D Λ) (pl : 0 < Λ)
    {z η : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (h : η ≤ z) :
    (SI.light*Λ)^3*(η*lowerCount v) ≤ q.tested.cuts.geometry.count z := by
  have a := q.volume_floor hz
  rw [q.tested.cuts.size z hz] at a
  have b := q.tested.cuts.outer
  rw [Dilation.volume_scale (mul_pos Spatial.light_pos pl) v.dom.oo.measurableSet] at b
  have h' := mul_le_mul h b.le
    (mul_nonneg (pow_pos (mul_pos Spatial.light_pos pl) 3).le measureReal_nonneg) hz.1
  exact (le_of_eq (by unfold lowerCount; ring)).trans
    ((mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 9*10^19)).trans a)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
