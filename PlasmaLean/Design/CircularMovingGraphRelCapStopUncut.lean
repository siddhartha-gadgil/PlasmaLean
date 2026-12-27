/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapSample
public import PlasmaLean.Design.CircularMovingGraphRelCapStopRuns

/-! # Stopping smoothed pulses on a common field history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {q m : Fin 6 → ℝ} {S T ρ M N P R δ : ℝ}
    {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}

open Rel.Transfer
open Rel.Kernel.Local.Reaction (Parameters)

theorem Pulse.uncut_stop (s : Sensors) (b : Calibrated) (B : Parameters)
    {e L U F : ℝ}
    {src : Source (charges e) T (B.loss+Sensors.shift B) B.A N P
      (combined B (s.theta b) (s.gain b B))}
    (r : Pulse src h masses masses_pos k p D δ R x₀ u₀ u f)
    (stop : FirstStop U L P (charges e) k p u)
    (z : s.follows b B src h δ f)
    (cap : ∀ t ∈ Icc 0 T, B.A+t*N ≤ s.v.M)
    (fast : s.w.χ = Rel.Transfer.Window.alphaGate)
    (one : ∀ x, ‖x‖ ≤ F → s.v.χ x = 1) (d : L ≤ F) :
    Pulse.Uncut b B src h δ u f x₀ u₀ := by
  have i t (ht : t ∈ Icc 0 T) := r.exact_at s b B ht z fast one ((stop.bound t ht).trans d)
  have j t (ht : t ∈ Icc 0 T) : (∫ x, rawLoss b B (atPoint (f t) x)) =
      ∫ x, localLoss s b B (atPoint (f t) x) :=
    (integral_congr_ae (i t ht).2).symm
  refine ⟨fun t ht => (i t ht).1,fun t ht => ?_,
    (r.controlled_continuous s b B cap).congr j,fun t => ?_⟩
  · rw [j t ht]
    exact ⟨(r.loss_integral s b B ht (cap t ht)).1.congr (i t ht).2,
      r.controlled_loss s b B ht (cap t ht)⟩
  have a : uIcc 0 t.val ⊆ Icc 0 T := uIcc_subset_Icc ⟨le_rfl,p⟩ t.property
  rw [intervalIntegral.integral_congr (fun l hl => j l (a hl))]
  exact r.controlled_balance s b B cap t

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
