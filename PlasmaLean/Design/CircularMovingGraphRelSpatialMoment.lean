/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWeights

/-! # Single-species contributions of the kinetic weak law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
variable {R t : ℝ} {i : Fin 6} {a h f : Space → ℝ} {v : Species.Momentum → ℝ}

theorem moment_one (ht : t ∈ Icc (0:ℝ) 10) (x : Space)
    (k : Integrable (fun p => h p * f p) (PhaseMoment.cap R)) (e : Matches R i v f) :
    (∫ y, v y * cellTest (select R i a h) (WithLp.toLp 2 (t,x)) y ∂Species.μ) =
      a x * ∫ p, h p * f p ∂PhaseMoment.cap R := by
  rw [← integral_const_mul]
  apply matches_integral e _ (k.const_mul _)
  · intro p hp
    change f p * select R i a h i (t,x,p) = _
    rw [(select_local ht x hp).eq_of_nhds]
    dsimp
    ring
  intro j n p
  simp [cellTest,select,n]

namespace Slot
variable (u : Slot) {c : Cell} {m q : Fin 6 → ℝ} {X : Transport.Values}
    {rate : Fin 6 → ℝ → ℝ} {x : Space}

theorem angular_one (ht : t ∈ Icc (0:ℝ) 10) (e : Matches u.R i c (u.f t x))
    (sc : ∀ p, u.Ω h p = rate i ‖p‖ * AngleTest.lap h p) :
    cellLap (select u.R i a h) rate (WithLp.toLp 2 (t,x)) c =
      a x * mean u.R (u.scatter h) t x := by
  rw [cellLap,Finset.sum_eq_single i]
  · rw [mean,← integral_const_mul]
    rw [PhaseMoment.cap,← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [e] with p hp
    rw [hp]
    by_cases j : p ∈ ball (0:Space) u.R
    · rw [indicator_of_mem j,indicator_of_mem j,scatter,sc]
      change _ * (_ * AngleTest.lap (fun v => select u.R i a h i (t,x,v)) p) = _
      rw [select_lap ht x j]
      ring
    simp [j]
  · intro j _ ne
    simp [cellTest,select,ne,AngleTest.lap,AngleTest.curve,Function.comp_def]
  simp

theorem stream_one (ht : t ∈ Icc (0:ℝ) 10) (ca : ContDiff ℝ ∞ a) (ch : ContDiff ℝ ∞ h)
    (e : Matches u.R i c (u.f t x))
    (vel : u.V = V (m i)) (acc : ∀ p, u.A t x p =
      q i • (readE X.1 + cross (V (m i) p) (readB X.1 + X.2))) :
    integralTest (Transport.streaming m q (select u.R i a h) t x X) c =
      a x * mean u.R (u.advect h) t x +
      fderiv ℝ a x (mean u.R (Cuts.transport u.f u.V h) t x) := by
  have j := (u.flows ch).slice t x
  have k := ((u.drift ch).slice t x).const_mul (a x)
  rw [integralTest,mean,mean,← integral_const_mul,← (fderiv ℝ a x).integral_comp_comm j,
    ← integral_add k ((fderiv ℝ a x).integrable_comp j)]
  apply matches_integral e _ (k.add ((fderiv ℝ a x).integrable_comp j))
  · intro p hp
    rw [select_stream ca ch ht x hp]
    simp only [advect,acc,Cuts.transport,vel, map_smul,smul_eq_mul,Pi.add_apply]
    ring
  intro j n p
  have zero : select u.R i a h j = 0 := by ext; simp [select,n]
  simp [Transport.streaming,zero]

end Slot

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
