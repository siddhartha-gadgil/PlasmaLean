/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierBudget

/-! # The actual mixed-rate two-point tests on the original solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {P₀ : ℝ}

/-- The multiplier is fixed before the choice of time window and normal cutoff.
Only the launch and diffusion remainders are included in the last two terms.
All constants are independent of the separation and weight scales. -/
theorem issued (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3)
    (cap : 0 < P₀) (i : Fin 6)
    (cl : ContDiff ℝ 1 (fun q => l.val (i,q)))
    (cr : ContDiff ℝ 1 (fun q => r₀.val (i,q))) :
    ∃ A C I H₀ : ℝ, 0 ≤ A ∧ 1 ≤ C ∧ 0 ≤ I ∧
      ∀ η ε : ℝ, 0 < η → η ≤ ε → ε ≤ 1 → ∀ v, Accept (rate i) ε v →
      ∃ G, Ready r i η (2*P₀) A C v G ∧
        ∀ ψ, Terminal T ψ → ∀ z, 0 < z →
          let W := probe η z P₀ ψ G
          0 ≤ total T (work r Q i (rate i) η W (timePart W)) +
            H₀ * total T W + I * (1+log (1/ε)) := by
  obtain ⟨A,C,a,c,m⟩ := mixed r i (law i) (2*P₀)
  obtain ⟨I,H₀,b,f⟩ := budget r src rate p law (by positivity : 0 < 2*P₀) A i cl cr
  refine ⟨A,C,I,H₀,a,c,b,fun η ε pe h l v k => ?_⟩
  obtain ⟨G,g⟩ := m η pe (h.trans l) h k
  refine ⟨G,g,fun ψ j z q => ?_⟩
  obtain ⟨_,test,u⟩ := admits g.toFactor j pe q cap a
  exact f test h l k u

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
