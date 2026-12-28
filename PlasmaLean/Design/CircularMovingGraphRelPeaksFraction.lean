/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksBudget

/-! # Converting a uniform rate estimate to a linked current fraction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

variable {K A : ℝ}

variable {δ ρ B η : ℝ} {κ : ℝ≥0}

open Flights GraphMetric.Dilation

theorem TimeControl.peaks (q : TimeControl r M) (he : 0 < ε) (pl : 0 < Λ)
    (sh : Shape κ ρ w.v w.H) (pr : 0 < ρ) (pη : 0 < η) (pb : 0 < B)
    (a : chargeThreshold ρ ε η B < w.l) (pd : 0 < δ)
    (sharp : ∀ z ∈ Ioo (-SI.light) SI.light, SharpReading r z A)
    (bound : ∀ b ∈ Ioc 0 δ, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
      slabRate r z b t ≤ B*Λ) : PeakReadings r η := by
  have p := (mul_pos pb pl).le
  have m := mul_nonneg (sq_nonneg SI.light) p
  refine ⟨_,m,charge_bound sh pr he pl pη a,?_,?_,δ,pd,?_⟩
  · intro z hz
    have l := q.law hz
    have h : |z/SI.light| < 1 := by
      rw [abs_div,abs_of_pos light_pos,div_lt_iff₀ light_pos,one_mul]
      exact abs_lt.mpr hz
    have e : SI.light*(z/SI.light) = z := mul_div_cancel₀ _ light_pos.ne'
    have peak := peak_from_rates (r:=r) (z:=z/SI.light) (A:=A) (M:=M) he pl
      (by rw [e]; exact l) (by rw [e]; exact sharp _ hz) p pd
      (fun b hb => bound b hb _ h.le)
    rw [e] at peak
    exact ⟨peak.tighten l m,fun _ ht => peak.closed l m ht,
      fun _ ht _ hu tu => l.interval_of_ae peak.ae ht hu tu⟩
  · intro t ht
    exact kinetic_from_rates he pl ht pd (fun b hb z hz => bound b hb z hz t ht)
  intro b hb z hz t ht
  exact mul_le_mul_of_nonneg_left (bound b hb z hz t ht) (sq_nonneg _)


end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
