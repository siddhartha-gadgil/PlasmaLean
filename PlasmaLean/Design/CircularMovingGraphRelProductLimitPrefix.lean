/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitWeak

/-! # Restriction of the selected kinetic sample to a shorter prefix -/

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
    {φ : Weight} {A : ℝ}

/-- Restrict the limit to a shorter prefix without changing representatives
or the subsequence. -/
theorem shorten (w : Sample T f S L C c s P F z g) (l : A ≤ S) :
    Sample T f A L C c s P F z g := by
  have d : Mild.Pulse.slab A ⊆ Mild.Pulse.slab S :=
    fun _ h => ⟨h.1,h.2.trans_le l⟩
  have m := Measure.restrict_mono d (le_refl (volume : Measure Spacetime))
  have k := Measure.prod_mono m (le_refl (Average.ν L))
  have v := ae_mono m w.tests
  have h := w.observations
  exact ⟨w.mono,(fun t p => w.reach t (p.trans_le l)),w.cap,w.meas,w.integrable,w.represents,
    w.out,w.bound,v,Mild.Pulse.throughout_of_slab v,
    ⟨h.joint,h.meas,fun i n => ae_mono k (h.box i n),fun i e n => ae_mono k (h.fuel i e n),
      fun i => ae_mono k (h.coarse i),fun i => ae_mono m (h.moments i)⟩,
    w.regional.subset d⟩

/-- On a fixed shorter interval, every sufficiently late path is already
defined up to that time. The kinetic test may be nonzero at its endpoint. -/
theorem weak_source_prefix (w : Sample T f S L C c s P F z g)
    (p : ∀ n, 0 ≤ T n) (box : ∀ n t, t ∈ Icc 0 (T n) → Box s.v.M (f n t))
    (fuel : ∀ n t, t ∈ Icc 0 (T n) → Capped fuels P.A (f n t))
    (pa : 0 ≤ A) (l : A < S) (h : Test φ) :
    Tendsto (fun n => ∫ t in (0:ℝ)..A,
      moment (offsetTest (c (z n)) φ) t (netSpatial src f (z n) t)) atTop
      (𝓝 (∫ t in (0:ℝ)..A, lawMoment s b P L g φ t)) := by
  refine ((w.shorten l.le).weak_source (src := src) p box fuel pa h).congr' ?_
  filter_upwards [w.mono.tendsto_atTop.eventually (w.reach A l)] with n d
  rw [min_eq_right d]

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
