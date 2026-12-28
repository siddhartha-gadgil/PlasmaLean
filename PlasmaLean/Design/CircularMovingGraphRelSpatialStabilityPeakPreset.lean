/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUnified

/-! # Kinetic bounds determined by the two zone distributions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift growth reach)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}


namespace Stability.Peak


/-- The spatial support radius may depend on the winding. Both phase
density and momentum support follow from the undilated column data. -/
theorem rebox {M M' J Λ : ℝ} {w : Total} {u : MaxwellGroup.State}
    (r : Initialized v H x y e 1 M' J R Λ w u)
    (s : Mild.Column.Shared x y M P₀) :
    Initialized v H x y e 1 M P₀ R Λ w u := by
  have b : ∀ᵐ z ∂Species.ν, w z ≤ M ∧ (z.2.2 ∉ closedBall 0 P₀ → w z = 0) := by
    filter_upwards [r.2.1] with z h
    by_cases i : Dilation.back Λ z.1 ∈ PhaseData.core v.R v.z
    · rw [h.1 i]
      exact s.inner.fits _ e z.2
    by_cases o : Dilation.back Λ z.1 ∈ PhaseData.core v.S v.w
    · rw [h.2.1 ⟨o,i⟩,one_mul]
      exact s.outer.fits _ e z.2
    rw [h.2.2 o]
    exact ⟨s.start.le,fun _ => rfl⟩
  exact ⟨⟨{ r.1.1 with
    box := (r.1.1.box.and b).mono fun _ h => ⟨h.1.1,h.2.1⟩
    momentum := b.mono fun _ h => h.2 },r.1.2⟩,r.2⟩

/-- All data that contribute to the kinetic radius. They are independent
of the winding, the launch charge scale, and the scattering rates. -/
structure Preset (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (P : Parameters) (P₀ N Q : ℝ) : Prop where
  half : Mild.Column.Shared x y (P.A/2) P₀
  hc : P.c = c
  hq : P.q = 0.01
  hn : 0 ≤ N
  hQ : P₀ ≤ Q
  sources : ∀ e : ℝ, ∀ F, ∀ g : Rel.Collision.A + 7000 ≤ F, ∀ d : 0 ≤ P.A+10*N,
    let s := Sensors.radial (P.A+10*N) d F g
    Nonempty (Mild.Source (charges e) 10 (P.loss+shift P) P.A N Q
      (combined P (s.theta a.p) (s.gain a.p P)))

theorem Preset.shared (z : Preset x y P P₀ N Q) : Mild.Column.Shared x y P.A P₀ :=
  z.half.enlarge (by linarith only [z.half.start]) le_rfl

theorem Preset.radial (z : Preset x y P P₀ N Q) : 0 ≤ P.A+10*N :=
  add_nonneg z.shared.start.le (mul_nonneg (by norm_num) z.hn)

theorem Preset.launch (z : Preset x y P P₀ N Q) : 0 < P₀ :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 215000) ((le_max_left ..).trans z.half.reach)

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
