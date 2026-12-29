/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandInstrument

/-! # A single-band comparison using the same local neutron source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace BandPass

variable {τ b c a ρ H h δ e Bmax η minD Z F t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    {w : Sample d x y a α draw} {D : Set Space}



open Drag

/-- The same sample, birth spectrum, time and production rate underlie
both tests. The continuous drag experiment holds the birth law fixed.
Detector errors on the two readouts may differ. -/
theorem distinguish (s : Whole w ρ H h δ e Bmax η minD Z F)
    (m : MeasurableSet D) (sub : D ⊆ shielded d w.Λ (a^2)) (pos : 0 < volume.real D)
    {σ j : ℝ} (p : σ ∈ Icc (0.1:ℝ) 1.8) (cj : j ∈ Icc 300 700)
    (u : t/a^2 ∈ Icc (2:ℝ) 10)
    {q : ℝ → ℝ} (low : Leakage 0.00004 (q ∘ shellK Collision.A))
    (high : Throughput 700 1100 0.9 q) :
    let k := a^2
    let f := ReactionLaw.distribution k w.run.cells t
    let S := ∫ z in D, production k d.a.p w.P (f z)
    let N := ∫ z in D, detected (q ∘ shellK Collision.A) (f z)
    let M := ∫ z in D, detector d x y w.Λ k t σ j q z
    0 < S ∧ N ≤ 0.0005*k*S ∧ 0.117*k*σ*S < M ∧
      (∀ Y R, Instrument k S N Y R → Y/R < 0.004*k) ∧
      (∀ Y R, Instrument k S M Y R → 0.007*k < Y/R) := by
  intro k f S N M
  have pk : 0 < k := pow_pos s.exterior.protected_pulse.scale 2
  have ht : t ∈ Icc 0 (k*10) :=
    ⟨(mul_pos (by norm_num : (0:ℝ) < 2) pk).le.trans ((le_div_iff₀ pk).mp u.1),
      ((div_le_iff₀ pk).mp u.2).trans_eq (mul_comm _ _)⟩
  have hs : 0 < S := (observe w.run pk w.hc w.hq ht m sub pos).2.pos
  have a₁ : N ≤ 0.0005*k*S := by
    rw [show (0.0005:ℝ) = 12.5 * 0.00004 by norm_num]
    exact (conversion w.run pk w.hc w.hq ht m sub pos (by norm_num) low).2
  have a₂ : 0.117*k*σ*S < M := by
    have g := lower high s m sub pos
      (lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.1) p.1) cj
      ⟨(show 1.10*σ ≤ 2 by linarith only [p.2]).trans u.1,u.2⟩
    convert! g using 1
    unfold S f k
    ring
  refine ⟨hs,a₁,a₂,fun _ _ r => r.small pk hs a₁,fun _ _ r => r.large pk hs ?_⟩
  refine le_trans ?_ a₂.le
  nlinarith only [mul_le_mul_of_nonneg_left p.1 (mul_pos pk hs).le]

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
