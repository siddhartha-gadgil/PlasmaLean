/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitPrefix

/-! # Physical weak source limits on the actual translated pulses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Sample

variable {S C L : ℝ} {T : ℕ → ℝ} {c : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters} {K : Set Spacetime}
    {ψ : Spacetime → Species.Momentum → ℝ}
    {b : Calibrated} {q : Fin 6 → ℝ} {M N Q : ℕ → ℝ}
    {src : ∀ n, Source q (T n) (P.loss + Sensors.shift P) (M n) (N n) (Q n)
      (Mild.combined P (s.theta b) (s.gain b P))}
    {φ : Weight} {A : ℝ} {m : Fin 6 → ℝ} {R δ : ℕ → ℝ}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ T n} {D : ℕ → Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State} {u : ∀ n, History (T n)}

variable (r : ∀ n, Mild.Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) (R n)
      (x₀ n) (u₀ n) (u n) (f n))
    (box : ∀ n, M n + T n*N n ≤ s.v.M) (fuel : ∀ n, M n ≤ P.A)

include r box fuel

/-- The two independent ceilings follow from the actual pulse bounds. -/
theorem physical_bounds :
    (∀ n t, t ∈ Icc 0 (T n) → Box s.v.M (f n t)) ∧
    (∀ n t, t ∈ Icc 0 (T n) → Capped fuels P.A (f n t)) := by
  constructor
  · intro n t l
    exact ((r n).evolution.box t l).mono ((add_le_add_right
      (mul_le_mul_of_nonneg_right l.2 (src n).safe.growth) _).trans (box n))
  intro n t l
  filter_upwards [(r n).fuel t l] with y d e
  exact ⟨(d e).1,(d e).2.trans (fuel n)⟩

variable (w : Sample T f S L C c s P F z g)

include w

/-- End-to-end collision and control limit for actual positive pulse paths.
The same sample gives the convergence for every compact kinetic test. -/
theorem collision (ps : 0 ≤ S) (h : Test φ) :
    Tendsto (fun n => ∫ t in (0:ℝ)..min (T (z n)) S, moment (offsetTest (c (z n)) φ) t
      ((src (z n)).spatial t (f (z n) t) - (P.loss + Sensors.shift P) • f (z n) t)) atTop
      (𝓝 (∫ t in (0:ℝ)..S, lawMoment s b P L g φ t)) := by
  obtain ⟨a,d⟩ := physical_bounds r box fuel
  exact w.weak_source (src := src) p a d ps h

/-- The full original pulse integrals converge for tests zero past the
limiting time. -/
theorem collision_full (ps : 0 ≤ S) (h : Test φ)
    (off : ∀ i t, S ≤ t → ∀ y, φ i (t,y) = 0) :
    Tendsto (fun n => ∫ t in (0:ℝ)..T (z n), moment (offsetTest (c (z n)) φ) t
      ((src (z n)).spatial t (f (z n) t) - (P.loss + Sensors.shift P) • f (z n) t)) atTop
      (𝓝 (∫ t in (0:ℝ)..S, lawMoment s b P L g φ t)) := by
  obtain ⟨a,d⟩ := physical_bounds r box fuel
  exact w.weak_source_full (src := src) p a d ps h off

/-- Identical conclusion on every fixed shorter prefix, without requiring
the test to vanish at that prefix's endpoint. -/
theorem collision_prefix (pa : 0 ≤ A) (l : A < S) (h : Test φ) :
    Tendsto (fun n => ∫ t in (0:ℝ)..A, moment (offsetTest (c (z n)) φ) t
      ((src (z n)).spatial t (f (z n) t) - (P.loss + Sensors.shift P) • f (z n) t)) atTop
      (𝓝 (∫ t in (0:ℝ)..A, lawMoment s b P L g φ t)) := by
  obtain ⟨a,d⟩ := physical_bounds r box fuel
  exact w.weak_source_prefix (src := src) p a d pa l h

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
