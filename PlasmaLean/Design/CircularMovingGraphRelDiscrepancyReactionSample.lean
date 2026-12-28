/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyReactionBound

/-! # Uniform reaction bounds and weak limits on independent time prefixes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Transfer Kernel.Local.Reaction Column.Change
open Average (Spacetime)
open scoped ENNReal
open Column.Sheet Column

variable {A L ε : ℝ} {D : Set Space} {V : Fin 6 → ℝ → ℝ}
    {ψ : Spacetime → ℝ} {φ : Fin 6 → XP → ℝ}

variable {T e M P B Z : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e M P B Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {s : Sensors}
    {F G : Fin 6 → Spacetime → Space → ℝ}


variable {S : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {C : ℝ} {a : ℕ → Space}
    {U : Fin 6 → ℕ → Spacetime → Space → ℝ} {z ι : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ} {J : Set Space}

theorem centered_slot (w : Sample τ f S L C a s par U z g) {n : ℕ}
    (t : A ≤ S) (ha : A ≤ τ (z n)) :
    ∀ᵐ x ∂volume.restrict (Pulse.slab A), ∀ i, centered U a z i n x =ᵐ[volume]
      Comparison.slot (cellsOf L (fun j => centered U a z j n) x) i := by
  refine representative_slot (par:=par) (s:=s) ?_ (fun i x => w.out i _ _)
  have j := w.observations.seq n
  have sub : Pulse.slab A ⊆ Pulse.slab S := fun _ m => ⟨m.1,m.2.trans_le t⟩
  have ms : MeasurableSet (Pulse.slab A) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ Space).measurable
  filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) j,ae_restrict_mem ms] with x h m
  have e : (fun i => aligned τ U a z i n x) = (fun i => centered U a z i n x) :=
    funext (aligned_eq (T:=τ) (z:=z) (n:=n) (x:=x) ⟨m.1,m.2.trans_le ha⟩)
  rw [← e]
  exact h

theorem sample_limit (w : Sample τ f S L C a s par U z g) (hi : StrictMono ι)
    {m : Fin 6 → XP → ℝ}
    (l : ∀ i, Weak (phase S L)
      (fun n y => |aligned τ U a z i (ι n) y.1 y.2 - c.phase r i y.1 y.2|) (m i))
    (h : A < S) (k : IsCompact D)
    (j : Integrable ψ (volume.restrict (sectionSet A D)))
    (b : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε) :
    Tendsto (fun n => ∑ i, ∫ y, probe ψ V i y *
      difference (fun j => centered U a z j (ι n)) (c.phase r) i y
        ∂sectionMeasure A D (closedBall 0 L))
      atTop (𝓝 (∑ i, ∫ y, probe ψ V i y * m i y ∂sectionMeasure A D (closedBall 0 L))) :=
  reaction_limit (fun i => Weak.prefix w hi (l i) h) k j b p

theorem sample_bound (w : Sample τ f S L C a s par U z g)
    (src : SourceRep T L d par (linePhase r.b r.g) Q) :
    ∃ K ≥ 0, ∀ {A ε : ℝ} {D J : Set Space} {G : Fin 6 → Spacetime → Space → ℝ}
        {ψ : Spacetime → ℝ} {V : Fin 6 → ℝ → ℝ} {φ : Fin 6 → XP → ℝ} (n : ℕ),
      A ≤ T → A ≤ S → A ≤ τ (z n) → Law A L s par d (fun i => centered U a z i n) G →
      Integrable ψ (volume.restrict (sectionSet A D)) →
      (∀ᵐ x ∂volume.restrict (sectionSet A D), 0 ≤ ψ x) → IsCompact J →
      (∀ i, Variation.Weight ε (V i)) → 0 < ε → ε ≤ 1 →
      (∀ i, Measurable (φ i)) →
      (∀ i, ∀ᵐ y ∂sectionMeasure A D J, φ i y ∈ Icc 0 (probe ψ V i y)) →
      (∑ i, ∫ y, φ i y * difference G (c.source Q) i y ∂sectionMeasure A D J) ≤
        K * ∑ i, ∫ y, probe ψ V i y * difference (fun j => centered U a z j n) (c.phase r) i y
          ∂sectionMeasure A D (closedBall 0 L) := by
  obtain ⟨K,p,b⟩ := reaction_bound c r s src
  refine ⟨K,p,?_⟩
  intro A ε D J G ψ V φ n t ts ha law
  have m : Continuous (move (a (z n))) := continuous_id.add continuous_const
  exact b t law (fun i => (w.meas i (z n)).comp
      ((m.measurable.comp measurable_fst).prodMk measurable_snd))
    (fun i x => w.out i _ _) (centered_slot w ts ha)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
