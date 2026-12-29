/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandReading

/-! # Continuous slowing forces counts in an intermediate band -/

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


open Drag

variable {τ b c k t σ j l g U Λ : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {D : Set Space} {q : ℝ → ℝ}

def detector (d : Device τ b) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (Λ k t σ j : ℝ) (q : ℝ → ℝ) :=
  piece d Λ k (reading x k t σ j q) (reading y k t σ j q)

theorem band_count (r : Throughput l g U q) (pk : 0 < k)
    (s : t/k ≤ 10) (m : 0 < volume.real D) :
    U * ((∫ w in D, exactField d x y Λ k t σ j l w) -
       (∫ w in D, exactField d x y Λ k t σ j g w)) ≤
      (∫ w in D, detector d x y Λ k t σ j q w) := by
  classical
  have f (a : ℝ) : IntegrableOn (exactField d x y Λ k t σ j a) D := piece_finite m
  have h : IntegrableOn (detector d x y Λ k t σ j q) D := piece_finite m
  rw [← integral_sub (f l) (f g),← integral_const_mul]
  apply integral_mono_ae (((f l).sub (f g)).const_mul _) h
  filter_upwards with w
  unfold detector exactField piece
  by_cases i : w ∈ central d Λ k
  · simp only [Pi.sub_apply,ite_eq_left i]
    exact reading_lower x r pk s
  simp only [Pi.sub_apply,ite_eq_right i]
  exact reading_lower y r pk s

variable {a ρ H h δ e Bmax η minD Z F : ℝ} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    {w : Sample d x y a α draw}

/-- At least the guaranteed efficiency times 0.13 slowing times
multiplied by the instantaneous neutron production. -/
theorem lower (r : Throughput 700 1100 U q) (s : Whole w ρ H h δ e Bmax η minD Z F)
    (m : MeasurableSet D) (sub : D ⊆ shielded d w.Λ (a^2)) (pos : 0 < volume.real D)
    (p : 0 < σ) (cj : j ∈ Icc 300 700) (u : t/a^2 ∈ Icc (1.10*σ) 10) :
    U * (a^2 * (σ * 0.13) *
      (∫ b in D, production (a^2) d.a.p w.P (ReactionLaw.distribution (a^2) w.run.cells t b))) <
      (∫ b in D, detector d x y w.Λ (a^2) t σ j q b) := by
  have pk := pow_pos s.exterior.protected_pulse.scale 2
  have ht : t ∈ Icc 0 (a^2*10) := by
    have j := (mul_pos (by norm_num : (0:ℝ) < 1.10) p).le.trans u.1
    exact ⟨by simpa only [zero_mul] using (le_div_iff₀ pk).mp j,((div_le_iff₀ pk).mp u.2).trans_eq (mul_comm _ _)⟩
  refine lt_of_lt_of_le ?_ (band_count r pk u.2 pos)
  apply mul_lt_mul_of_pos_left _ r.pos
  apply lt_of_lt_of_le _ (absolute_lower s m sub pos p
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 300) cj.1)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨(mul_le_mul_of_nonneg_left (narrow_age cj).2.le p.le).trans
      ((mul_comm _ _).trans_le u.1),u.2⟩)
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (narrow_age cj).1 p) pk)
    (observe w.run pk w.hc w.hq ht m sub pos).2.pos

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
