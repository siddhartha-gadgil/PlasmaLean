/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRange

/-! # Particle inventory and flux comparisons from the same thermal histories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

variable {P : Measure Book} {K C E Y : ℝ} {r : Measurement d}

variable {α₀ L₀ H₀ l joules : ℝ} {Q : Fin 4 → Measure Book}
    {X : Gross.Angle → Space} {T : Set Space}

/-- The number of histories that ever meet the chart, their fraction in
units of launch electrons, and both one-way phase fluxes per history.
The last comparison is only for the fuels and electrons. -/
structure Readings (r : Measurement d) (X : Gross.Angle → Space) (T : Set Space)
    (Q : Fin 4 → Measure Book) (L₀ H₀ : ℝ) : Prop where
  counts : Counts Q (range X) α (SI.light*Λ) L₀ H₀
  normalized :
    let ℓ := SI.light*Λ
    let M := (Q (position .electron)).real (Crossing.residents (Gross.region T ℓ) 0)
    let D := Gross.initial T .electron
    0 < M ∧ ∀ i : Fin 4,
      let a := Rapid.reduction (α i.castSucc.castSucc)
      (Q i).real (reaching (range X) ℓ) / M ∈
        Icc (L₀ / D / (a * ℓ)) (H₀ / D / (a * ℓ))
  directions : ∀ j : PulseSpecies,
    let ℓ := SI.light*Λ
    let N := (Q (position j)).real (reaching (range X) ℓ)
    let Z := referenceRatio x X T j
    let D := Gross.initial T j
    let a := Rapid.reduction (α (position j).castSucc.castSucc)
    0 < N ∧ 0 < Z/(H₀/D) ∧ 0 < Z/(L₀/D) ∧ ∀ σ : ℝ, |σ| = 1 →
      r.count (ℓ • X) j σ I / N ∈ Icc (Z/(H₀/D)*a) (Z/(L₀/D)*a)

theorem Counts.readings (p : 0 < L₀) (q : 0 < H₀)
    (price : Counts Q (range X) α (SI.light*Λ) L₀ H₀)
    (h : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (g : ∀ i, Process D r.system i (Q i))
    (me : MeasurableSet T) (vol : 0 < volume.real T)
    (sh : expand Λ T ⊆ shieldInner v W w Λ) (cr : r.Crossings X T l joules) :
    Readings r X T Q L₀ H₀ := by
  refine ⟨price,?_,?_⟩
  · have n := Gross.initial_pos vol .electron
    have z := resident_mass h.preserved obs (j:=.electron) (g _) me vol sh
    have a := mul_pos light_pos d.length
    dsimp only
    rw [z]
    refine ⟨by positivity,?_⟩
    intro i
    have f := one_pos.trans_le (Rapid.one_le_reduction (α i.castSucc.castSucc))
    have w := price i
    dsimp only at w ⊢
    rw [mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    exact ⟨le_trans (le_of_eq (by field_simp)) w.1,w.2.trans_eq (by field_simp)⟩
  intro j
  have n := Gross.initial_pos vol j
  obtain ⟨u,w⟩ := price.bounds h obs j (g _) me vol sh
  exact ratio h obs (g _) me vol sh cr (div_pos p n) (div_pos q n) u w

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
