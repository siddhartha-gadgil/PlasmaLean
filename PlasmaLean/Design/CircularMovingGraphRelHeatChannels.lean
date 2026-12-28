/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelHeatMeter
public import PlasmaLean.Design.CircularMovingGraphRelHeatEquation

/-! # Separate accounting for photons and controlled extraction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

open Pulse PhaseData Spatial Cuts
open PlasmaLean.Contract

namespace Distributed

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {tol : ℝ}

variable {D : Set Space} {B s t : ℝ} {q : ℝ → Space → ℝ}

/-- A nonnegative subchannel inherits the compact support and the ceiling. -/
theorem Source.subchannel (h : Source D B q) {f : ℝ → Space → ℝ}
    (m : Measurable (Function.uncurry f)) (n : ∀ t x, f t x ∈ Icc 0 (q t x)) :
    Source D B f := by
  refine ⟨h.compact,m,fun t x => ⟨(n t x).1,(n t x).2.trans (h.bound t x).2⟩,?_⟩
  intro t ht
  filter_upwards [h.isolated t ht] with z e j
  exact le_antisymm ((n t z).2.trans_eq (e j)) (n t z).1

/-- The accumulated energies for separate channels add pointwise. -/
theorem Source.gain_add {f : ℝ → Space → ℝ} (h : Source D B q) (k : Source D B f)
    (t : ℝ) (z : Space) : gain D (q+f) t z = gain D q t z + gain D f t z := by
  rw [gain,gain,gain,← intervalIntegral.integral_add (h.time z 0 t) (k.time z 0 t)]
  apply intervalIntegral.integral_congr
  intro r _
  by_cases i : z ∈ D
  · simp only [intake,indicator_of_mem i,Pi.add_apply]
  simp [intake,indicator_of_notMem i]

/-- The ideal local controller alone, excluding radiation and kinetic
energy retained in reaction products. -/
def controller (b : Calibrated) (P : Parameters) (u : ℝ → Space → Cell) :=
  Operation.power (Operation.extracted b P) u

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


variable {Λ : ℝ} {s : Sensors}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

variable {ε C : ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- Either channel separately can feed a passive reservoir. This lets the
radiation be accounted at emission even when no local photon capture is assumed. -/
theorem channels (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) (pl : 0 < Λ) :
    Source (wallSourceRegion v Λ) (ceiling P) r.input.powers.rad ∧
    Source (wallSourceRegion v Λ) (ceiling P) (controller a.p P r.cells) := by
  have j := source r pl
  have d := cells r
  have e (t z) : cooling a.p P r.cells t z =
      r.input.powers.rad t z + controller a.p P r.cells t z := by
    rw [cooling_split]
    rfl
  refine ⟨j.subchannel ((Operation.radiation_meter a.p d.nonneg).power_bound d).meas ?_,
    j.subchannel ((Operation.extracted_meter a.p d.nonneg).power_bound d).meas ?_⟩
  · intro t z
    rw [e]
    exact ⟨(split_nonneg r t z).1,le_add_of_nonneg_right (split_nonneg r t z).2⟩
  intro t z
  rw [e]
  exact ⟨(split_nonneg r t z).2,le_add_of_nonneg_left (split_nonneg r t z).1⟩

/-- With any allowed temperature rise, a fixed positive volumetric capacity
suffices throughout the ten-second pulse. It depends only on the reaction
parameters and the desired margin. -/
def provision (P : Parameters) (Δ : ℝ) := (10*ceiling P + 1) / Δ

/-- The same installed capacity density works for all three choices of input. -/
theorem install (h : Source D (ceiling P) q) {Δ : ℝ} (pd : 0 < Δ) :
    Passive D q (provision P Δ) Δ (temperature D q (provision P Δ)) := by
  have b := h.nonneg
  apply h.passive
  · unfold provision
    positivity
  rw [provision,mul_div_cancel₀ _ pd.ne']
  exact lt_add_one _

end Distributed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
