/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFixed

/-! # A uniform reaction price and all shorter-prefix tests for a single subsequence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

open Column Column.Sheet Column.Change Rel.Transfer Rel.Kernel Rel.Kernel.Local.Reaction Planar
open Column.Change.WeakSpin

variable {T e B P N Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e B P N Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    {S A C R ε K : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {g : Fin 6 → Spacetime → Space → ℝ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z ι : ℕ → ℕ}
    {M : Fin 6 → XP → ℝ} {δ : ℕ → ℝ}
    {D : Set Space} {φ χ : Weight} {ψ : Spacetime → ℝ} {W : Fin 6 → ℝ → ℝ}
    {U : Spacetime → Values} {V : ℕ → Spacetime → Values} {F₀ : ℕ → Profile}

/-- An upper test envelope, without radial holes in the envelope itself. -/
structure Envelope (A : ℝ) (D : Set Space) (R ε : ℝ) (φ : Weight)
    (ψ : Spacetime → ℝ) (W : Fin 6 → ℝ → ℝ) : Prop where
  localTest : Local A D R φ
  integrable : Integrable ψ (volume.restrict (sectionSet A D))
  nonnegative : ∀ᵐ x ∂volume.restrict (sectionSet A D), 0 ≤ ψ x
  weight : ∀ i, Variation.Weight ε (W i)
  positive : 0 < ε
  small : ε ≤ 1
  bound : ∀ i, ∀ᵐ y ∂zone A D R, test φ i y ≤ probe ψ W i y

/-- The reaction constant is chosen before the prefix, weights, spatial
patch, comparison scale, or approximant are specified. -/
def Price (S : ℝ) (τ : ℕ → ℝ) (a : ℕ → Space) (s : Sensors)
    (F : Fin 6 → ℕ → Spacetime → Space → ℝ) (z : ℕ → ℕ)
    (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (K : ℝ) :=
  ∀ {A R ε : ℝ} {D : Set Space} {φ : Weight} {ψ : Spacetime → ℝ} {W : Fin 6 → ℝ → ℝ}
    {G : Fin 6 → Spacetime → Space → ℝ} (n : ℕ),
    A ≤ T → A ≤ S → A ≤ τ (z n) → Law A L s par d (fun i => centered F a z i n) G →
    Envelope A D R ε φ ψ W →
    sourceCost (zone A D R) φ G (c.source Q) ≤
      K * form (zone A D L) (probe ψ W) (difference (fun i => centered F a z i n) (c.phase r))

theorem price (w : Sample τ f S L C a s par F z g)
    (src : SourceRep T L d par (linePhase r.b r.g) Q) : ∃ K ≥ 0, Price c r S τ a s F z Q K := by
  obtain ⟨K,h,t⟩ := sample_bound c r w src
  refine ⟨K,h,?_⟩
  intro A R ε D φ ψ W G n j y u l b
  exact t n j y u l b.integrable b.nonnegative (isCompact_closedBall 0 R)
    b.weight b.positive b.small b.localTest.test_meas
    (fun i => (b.bound i).mono fun y v => ⟨b.localTest.nonneg i (unpack y),v⟩)

theorem integrable_source (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (k : IsCompact D) (A R : ℝ) (i : Fin 6) :
    Integrable (Function.uncurry (c.source Q i)) (zone A D R) := by
  let : IsFiniteMeasure (zone A D R) := zone_finite A R k
  obtain ⟨M,_,l⟩ := c.source_cap r src
  exact Integrable.of_bound (c.source_meas r src i).aestronglyMeasurable M
    (ae_of_all _ fun y => l i y.1 y.2)

theorem integrable_physical {F G : Fin 6 → Spacetime → Space → ℝ}
    (law : Law A L s par d F G) (k : IsCompact D) (R : ℝ) (i : Fin 6) :
    Integrable (Function.uncurry (G i)) (zone A D R) := by
  let : IsFiniteMeasure (zone A D R) := zone_finite A R k
  obtain ⟨M,_,l⟩ := law.bound
  exact Integrable.of_bound (law.meas i).aestronglyMeasurable M (ae_of_all _ fun y => l i y.1 y.2)

/-- Data on one patch of a translated, stopped sequence. -/
structure Prefix (S A C R : ℝ) (D : Set Space) (τ : ℕ → ℝ) (f : ℕ → ℝ → Total)
    (a : ℕ → Space) (s : Sensors)
    (F : Fin 6 → ℕ → Spacetime → Space → ℝ) (z ι : ℕ → ℕ)
    (g : Fin 6 → Spacetime → Space → ℝ)
    (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (K : ℝ)
    (δ : ℕ → ℝ) (V : ℕ → Spacetime → Values) (U : Spacetime → Values)
    (F₀ : ℕ → Profile) (M : Fin 6 → XP → ℝ) : Prop where
  target : A ≤ T
  short : A < S
  cap : L ≤ R
  data : Sample τ f S L C a s par F z g
  source : SourceRep T L d par (linePhase r.b r.g) Q
  cost : Price c r S τ a s F z Q K
  dynamics : Dynamics A D R masses angle δ V U
  mono : StrictMono ι
  limit : ∀ i, Weak (phase S L)
    (fun n y => |aligned τ F a z i (ι n) y.1 y.2 - c.phase r i y.1 y.2|) (M i)
  tests : ∀ᶠ n in atTop, A ≤ τ (z (ι n)) ∧
    ∃ G, Law A L s par d (fun i => centered F a z i (ι n)) G ∧
      Tests A masses (charges e) angle (δ n) (F₀ n)
        (fun i => centered F a z i (ι n)) G (V n)

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
