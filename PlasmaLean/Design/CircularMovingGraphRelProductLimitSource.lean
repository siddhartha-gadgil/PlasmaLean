/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitSample

/-! # Testing the actual spatial operator before angular scattering -/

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

/-- The physical approximation in this integral is the actual spatial
source with its auxiliary loss shift removed. This excludes the separate
jump approximation to angular diffusion. -/
theorem source (w : Sample T f S L C c s P F z g)
    (p : ∀ n, 0 ≤ T n) (box : ∀ n t, t ∈ Icc 0 (T n) → Box s.v.M (f n t))
    (fuel : ∀ n t, t ∈ Icc 0 (T n) → Capped fuels P.A (f n t))
    (mk : MeasurableSet K) (fk : volume K < ⊤) (sub : K ⊆ Mild.Pulse.slab S)
    (d : LabTest (volume.restrict K) ψ) :
    Tendsto (fun n => ∫ t in (0:ℝ)..T (z n), ∫ x, Rel.Kernel.Local.Reaction.patch K
      (fun v y => ∫ l, ((src (z n)).spatial v (f (z n) v) -
        (P.loss + Sensors.shift P) • f (z n) v : Total) (y + c (z n),l) *
          ψ (WithLp.toLp 2 (v,y)) l ∂Species.μ) t x)
      atTop (𝓝 (∫ x in K, ∫ l, s.law b P (cellsOf L g x) l * ψ x l ∂Species.μ)) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using fk⟩
  apply ((w.regional.subset sub).law b d).endpoint (fun n => p (z n)) mk
  · intro n x j
    rw [aligned_zero j]
    simp [vacuum_law]
  intro n
  filter_upwards [w.actual n,ae_restrict_mem measurableSet_Ioc] with t h e
  have u := Ioc_subset_Icc_self e
  have l := spatial_law (src (z n)) t (box _ _ u) (fuel _ _ u)
  filter_upwards [h,(measurePreserving_add_right volume (c (z n))).quasiMeasurePreserving.ae l]
    with x h₁ h₂
  rw [h₁]
  apply integral_congr_ae
  filter_upwards [h₂] with y v
  rw [v]

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
