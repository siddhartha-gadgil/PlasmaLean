/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationError

/-! # Two accuracy horizons for a potentially nonmonotone measured signal -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

/-- Horizon of accuracy from release, and last accurate time even
if the signal ceases to be accurate and then re-enters the band. -/
def firstHorizon (Y : ℝ → ℝ) (H η : ℝ) :=
  sSup {a ∈ Icc (0:ℝ) 10 | ∀ t ∈ Ioc (0:ℝ) a, Accurate (Y t) H η t}

def lastHorizon (Y : ℝ → ℝ) (H η : ℝ) :=
  sSup {a ∈ Icc (0:ℝ) 10 | 0 < a → Accurate (Y a) H η a}

structure Bracket (Y : ℝ → ℝ) (H η S z ε : ℝ) : Prop where
  positive : 0 < H
  early : ∀ t ∈ Ioc (0:ℝ) 10, S*t ≤ z-ε → Accurate (Y t) H η t
  necessary : ∀ t ∈ Ioc (0:ℝ) 10, Accurate (Y t) H η t → S*t ≤ z+ε
  horizons : z-ε ≤ S*firstHorizon Y H η ∧
    S*firstHorizon Y H η ≤ S*lastHorizon Y H η ∧ S*lastHorizon Y H η ≤ z+ε

variable {Y : ℝ → ℝ} {H η R z ε : ℝ}

theorem bracket_of_bounds (a : 0 < H) (g : 0 < R) (r : 0 < z) (o : 0 < ε) (k : z ≤ R)
    (u : ∀ t ∈ Ioc (0:ℝ) 10, R*t ≤ z-ε → Accurate (Y t) H η t)
    (v : ∀ t ∈ Ioc (0:ℝ) 10, Accurate (Y t) H η t → R*t ≤ z+ε) :
    Bracket Y H η R z ε := by
  let E := {a ∈ Icc (0:ℝ) 10 | ∀ t ∈ Ioc (0:ℝ) a, Accurate (Y t) H η t}
  let L := {a ∈ Icc (0:ℝ) 10 | 0 < a → Accurate (Y a) H η a}

  have z₀ : (0:ℝ) ∈ E := ⟨⟨le_rfl,by norm_num⟩,fun _ w => (w.1.not_ge w.2).elim⟩
  have sub : E ⊆ L := fun t h => ⟨h.1,fun w => h.2 t ⟨w,le_rfl⟩⟩
  have b : BddAbove L := ⟨10,fun _ e => e.1.2⟩
  have j : sSup E ≤ sSup L := csSup_le_csSup b ⟨0,z₀⟩ sub
  refine ⟨a,u,v,?_,mul_le_mul_of_nonneg_left j g.le,?_⟩
  · apply (div_le_iff₀' g).mp
    rcases le_total (z-ε) 0 with h|h
    · exact (div_nonpos_of_nonpos_of_nonneg h g.le).trans (le_csSup (b.mono sub) z₀)
    have p : (z-ε)/R ≤ 10 := (div_le_iff₀ g).mpr (by linarith)
    refine le_csSup (b.mono sub) ⟨⟨div_nonneg h g.le,p⟩,?_⟩
    exact fun t ht => u t ⟨ht.1,ht.2.trans p⟩ ((le_div_iff₀' g).mp ht.2)
  apply (le_div_iff₀' g).mp
  apply csSup_le (show L.Nonempty from ⟨0,sub z₀⟩)
  intro t h
  rcases h.1.1.eq_or_lt with e|e
  · rw [← e]; positivity
  exact (le_div_iff₀' g).mpr (v t ⟨e,h.1.2⟩ (h.2 e))

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
