/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitEndpoint

/-! # Physical source and cooling integrals on the selected trajectories -/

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

variable (w : Sample T f S L C c s P F z g)

include w

/-- Compatibility with the time interval of each path, including pulses
longer than the common time used for the limit. -/
theorem actual (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 (T (z n))), ∀ᵐ x : Space,
      familyOf L (aligned T F c z) n (WithLp.toLp 2 (t,x)) =
        atPoint (f (z n) t) (x + c (z n)) := by
  have v : ∀ᵐ t ∂volume, t ≠ T (z n) := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae (aligned_cell w.represents w.cap c z n),
    ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae v] with t l a b
  exact l.mono fun _ k => k ⟨a.1,lt_of_le_of_ne a.2 b⟩

/-- Every strongly convergent observation vanishing at vacuum can be
integrated on the original pulse, with its own temporal endpoint. -/
theorem tested (p : ∀ n, 0 ≤ T n) (mk : MeasurableSet K)
    (A : Spacetime → Cell → ℝ) (vac : ∀ x, A x 0 = 0)
    (a : StrongScalar (volume.restrict K)
      (fun n x => A x (familyOf L (aligned T F c z) n x)) (fun x => A x (cellsOf L g x))) :
    Tendsto (fun n => ∫ t in (0:ℝ)..T (z n), ∫ x, Rel.Kernel.Local.Reaction.patch K
      (fun v y => A (WithLp.toLp 2 (v,y)) (atPoint (f (z n) v) (y + c (z n)))) t x)
      atTop (𝓝 (∫ x in K, A x (cellsOf L g x))) := by
  apply a.endpoint (fun n => p (z n)) mk
  · intro n x j
    rw [aligned_zero j,vac]
  intro n
  filter_upwards [w.actual n] with t u
  filter_upwards [u] with x d
  rw [d]

variable (b : Calibrated) (p : ∀ n, 0 ≤ T n) (mk : MeasurableSet K) (fk : volume K < ⊤)
    (sub : K ⊆ Mild.Pulse.slab S)

include p mk fk sub

/-- The tested physical law, including both fuel removals, both daughter
gains, helium slowing and both electron resets. -/
theorem law (d : LabTest (volume.restrict K) ψ) :
    Tendsto (fun n => ∫ t in (0:ℝ)..T (z n), ∫ x, Rel.Kernel.Local.Reaction.patch K
      (fun v y => ∫ l, s.law b P (atPoint (f (z n) v) (y + c (z n))) l *
        ψ (WithLp.toLp 2 (v,y)) l ∂Species.μ) t x)
      atTop (𝓝 (∫ x in K, ∫ l, s.law b P (cellsOf L g x) l * ψ x l ∂Species.μ)) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using fk⟩
  exact w.tested p mk (fun x u => ∫ l, s.law b P u l * ψ x l ∂Species.μ)
    (fun x => by simp [vacuum_law]) ((w.regional.subset sub).law b d)

/-- The local cooling loss in the energy balance has the same limit on
the same patch and sequence. -/
theorem loss :
    Tendsto (fun n => ∫ t in (0:ℝ)..T (z n), ∫ x, Rel.Kernel.Local.Reaction.patch K
      (fun v y => localLoss s b P (atPoint (f (z n) v) (y + c (z n)))) t x)
      atTop (𝓝 (∫ x in K, localLoss s b P (cellsOf L g x))) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using fk⟩
  exact w.tested p mk (fun _ => localLoss s b P) (fun _ => vacuum_loss s b P)
    ((w.regional.subset sub).removed b)

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
