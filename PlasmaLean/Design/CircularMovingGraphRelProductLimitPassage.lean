/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitNet

/-! # Passage to the weak kinetic balance on every strict prefix -/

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

variable (w : Sample T f S L C c s P F z g)
    {G : Species.Phase → ℝ} {J H : ℝ}
    (a : A ∈ Ioo 0 S) (h : Test φ) (d : ∀ i, ContDiff ℝ 1 (φ i))

include r box fuel w a h d

/-- All smooth compact moments converge at the actual prefix time, without
any prior information on the limit distribution at that time. This gives a
canonical weak trace even at exceptional times of space-time convergence. -/
theorem passage_trace
    (init : Tendsto (fun n => moment (offsetTest (c (z n)) φ) 0 (x₀ (z n))) atTop
      (𝓝 (initialMoment φ G)))
    (ang : Tendsto (fun n => ∫ t in (0:ℝ)..A, moment (offsetTest (c (z n)) φ) t
      ((RelJump.multi hr (δ (z n))).generator 1 (δ (z n)) (f (z n) t))) atTop (𝓝 J))
    (fly : Tendsto (fun n => ∫ t in (0:ℝ)..A, moment
      (stream m q (E (k (z n)) (p (z n)) (u (z n)))
        (B (k (z n)) (p (z n)) (D (z n)) (u (z n))) (offsetTest (c (z n)) φ))
      t (f (z n) t)) atTop (𝓝 H)) :
    Tendsto (fun n => moment (offsetTest (c (z n)) φ) A (f (z n) A)) atTop
      (𝓝 (initialMoment φ G + ((∫ t in (0:ℝ)..A, lawMoment s b P L g φ t) + J) + H)) := by
  have j := w.collision_prefix r box fuel a.1.le a.2 h
  apply ((init.add (j.add ang)).add fly).congr'
  filter_upwards [w.mono.tendsto_atTop.eventually (w.reach A a.2)] with n l
  have p := (r (z n)).test_identity (offset_smooth (c (z n)) d)
    (show A ∈ Icc 0 (T (z n)) from ⟨a.1.le,l⟩)
  rw [split_net (r (z n)) (offset_test _ h) A] at p
  exact p.symm

/-- The finite endpoint terms vanish for every test zero at the chosen
prefix. No identification of the limiting time slice there is required. -/
theorem passage (off : ∀ i y, φ i (A,y) = 0)
    (init : Tendsto (fun n => moment (offsetTest (c (z n)) φ) 0 (x₀ (z n))) atTop
      (𝓝 (initialMoment φ G)))
    (ang : Tendsto (fun n => ∫ t in (0:ℝ)..A, moment (offsetTest (c (z n)) φ) t
      ((RelJump.multi hr (δ (z n))).generator 1 (δ (z n)) (f (z n) t))) atTop (𝓝 J))
    (fly : Tendsto (fun n => ∫ t in (0:ℝ)..A, moment
      (stream m q (E (k (z n)) (p (z n)) (u (z n)))
        (B (k (z n)) (p (z n)) (D (z n)) (u (z n))) (offsetTest (c (z n)) φ))
      t (f (z n) t)) atTop (𝓝 H)) :
    0 = initialMoment φ G + ((∫ t in (0:ℝ)..A, lawMoment s b P L g φ t) + J) + H := by
  have j := w.collision_prefix r box fuel a.1.le a.2 h
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    ((init.add (j.add ang)).add fly)
  filter_upwards [w.mono.tendsto_atTop.eventually (w.reach A a.2)] with n l
  exact split_identity (r (z n)) h d ⟨a.1.le,l⟩ off (c (z n))

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
