/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildPrepared
public import PlasmaLean.Design.CircularMovingGraphRelCapStopHit

/-! # Stopping smoothed pulses on a common field history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open Rel.Kernel.Local.Reaction

variable {e P R σ T S d L : ℝ} {b : Parameters} {w : Total}
    {x₀ : MaxwellGroup.State} {G : ℝ → Cell → Cell} {θ : Activation 1}
    {H : Space → Space} {a : Source (charges e) T (b.loss+σ) b.A d P (combined b θ G)}
    {p : 0 ≤ T}

theorem Runs.prefix (r : Runs a p H R w x₀) (ps : 0 ≤ S) (le : S ≤ T) :
    Runs (a.prefix le) ps H R w x₀ := by
  intro k
  obtain ⟨D,bg,v⟩ := r k
  refine ⟨D,bg,?_⟩
  intro rate h δ pd
  obtain ⟨u,f,g,_⟩ := v rate h δ pd
  exact ⟨prefixHistory le u,f,g.prefix ps le,Pulse.physical b θ (g.prefix ps le)⟩

theorem Runs.stop (r : Runs a p H R w x₀) (pt : 0 < T) (lp : P < L)
    (k : MaxwellGroup.Kernel) :
    ∃ D : Flight.Field, (∀ t x, D.val t x = ∫ y, k.f (x-y) • H y) ∧
      ∀ rate : Fin 6 → ℝ → ℝ, ∀ h : ∀ i, Measurable (rate i), ∀ δ > 0,
        ∃ S : ℝ, ∃ ps : 0 < S, ∃ le : S ≤ T, ∃ u f,
        Pulse a h masses masses_pos k p D δ R w x₀ u f ∧
        Pulse (a.prefix le) h masses masses_pos k ps.le D δ R w x₀ (prefixHistory le u) f ∧
        FirstStop T L P (charges e) k ps.le (prefixHistory le u) ∧
        (∀ t ∈ Icc 0 S, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f t z = 0) ∧
        ∀ t ∈ Icc 0 S, ∀ᵐ x, ∀ᵐ y ∂Species.μ,
          (a.prefix le).net h δ t (f t) (x,y) =
            actual b θ σ G t (atPoint (f t) x) y + diffusion rate δ (f t) x y := by
  obtain ⟨D,bg,v⟩ := r k
  refine ⟨D,bg,?_⟩
  intro rate h δ pd
  obtain ⟨u,f,g,_⟩ := v rate h δ pd
  obtain ⟨S,ps,le,pr,st,cap⟩ := g.stop pt lp
  exact ⟨S,ps,le,u,f,g,pr,st,cap,Pulse.physical b θ pr⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
