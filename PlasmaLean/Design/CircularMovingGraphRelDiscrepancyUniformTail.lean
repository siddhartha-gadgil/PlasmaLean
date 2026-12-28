/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformLaw

/-! # Uniform lateral estimate on any sufficiently late prefix -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Spatial
variable (c : Coordinates) {T L v R C B A ρ M N : ℝ} {X K : Set Space}
    {f : Domain → ℝ} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {Y : ℕ → Fin 6 → Spacetime → Space → ℝ}

theorem tail (i : Fin 6) (pl : 0 ≤ L) (p : 0 ≤ T)
    (sg : Sample.Singular L rate) (k : IsCompact X) (mk : MeasurableSet K)
    (cover : ∀ x ∈ K, closedBall x T ⊆ X) (hz : ∀ x ∈ K, |c.axial x|+T ≤ R)
    (a : Measurable f) (b : ∀ x, |f x| ≤ B) (pc : 0 ≤ C)
    (obs : ∀ᶠ j in atTop, Observed q m pm h A T ρ M N X (Y j))
    (me : ∀ j, Measurable (Function.uncurry (Y j i)))
    (box : ∀ᶠ j in atTop, ∀ᵐ y ∂zone T X L, |diff c f (Y j i) y| ≤ C)
    (lim : Tendsto (fun j => ∫ y, |diff c f (Y j i) y| ∂zone T X L) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ᵐ z ∂volume.restrict (K ×ˢ Icc 0 T),
        |discrepancy (cost L (diff c f (Y j i))) z| ≤ ε := by
  obtain ⟨n,u⟩ := eventually_atTop.1 box
  have e := uniform c (Y:=fun j => Y (j+n)) i pl p sg k mk cover hz a b pc
    ((tendsto_add_atTop_nat n).eventually obs) (fun j => me (j+n))
    (fun j => u _ (Nat.le_add_left n j))
    (lim.comp (tendsto_add_atTop_nat n))
  intro ε pe
  obtain ⟨m,v⟩ := eventually_atTop.1 (e ε pe)
  refine eventually_atTop.2 ⟨m+n,fun j hj => ?_⟩
  have w := v (j-n) (by omega)
  rwa [Nat.sub_add_cancel (by omega : n ≤ j)] at w

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
