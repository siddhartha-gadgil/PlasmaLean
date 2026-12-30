/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRicePopulation
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceReturn

/-! # Mean counts on both marks for all four thermal species -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Orbit.Magnetic.Passage.Rice
open Gross.Tree Gross.Tree.Kinetic

variable {i : Fin 4} {P : Measure Book} {r : Measurement d}

variable {Q : Fin 4 → Measure Book} {L₀ H₀ : ℝ}

/-- Absolute one-direction flux at reference size, without dividing
by the initial population. The latter vanishes for helium. -/
def unitFlux {k : Rel.Kernel.Preparation} (x : Zone k c 1)
    (X : Gross.Angle → Space) (i : Fin 4) :=
  Gross.amount x X i (fun _ => 1) I / 2

theorem torus_returns (e : EmbeddedTorus R Z)
    (f : range (torusMap (Λ • R) (Λ • Z)) ⊆ shieldInner v W w Λ)
    (p : 0 < L₀) (q : 0 < H₀)
    (k : Counts Q (range (torusMap R Z)) α (SI.light*Λ) L₀ H₀)
    (h : d.Preserved y r.cells) (g : Process D r.system i (Q i))
    {σ : ℝ} (s : |σ| = 1)
    (b : Exact (Q i) (Gross.region (core R Z) (SI.light*Λ)) σ
      (r.transfer ((SI.light*Λ) • torusMap R Z) i (fun _ => 1) σ I)) :
    Returns (Q i) (core R Z) (range (torusMap R Z)) (SI.light*Λ) σ
      (unitFlux x (torusMap R Z) i) (Rapid.reduction (α i.castSucc.castSucc)) L₀ H₀ := by
  have t := e.periodicTorus.isCompact_range_torusMap.isClosed
  have m : range ((SI.light*Λ) • torusMap R Z) ⊆ protectedSI v W w Λ := by
    rw [torusMap_dilate] at f
    rintro _ ⟨w,rfl⟩
    exact physical_point (f (mem_range_self w))
  rw [r.transfer_half h m (contDiff_const.smul e.toPeriodicC2Torus.contDiff_torusMap)
    s measurableSet_Icc Subset.rfl _ continuous_const (fun _ => rfl),
    Gross.amount_scale,mul_div_assoc] at b
  exact returns g (mul_pos light_pos d.length) (t.isOpen_compl.pathComponentIn _)
    (component_frontier t _) t p q (one_pos.trans_le (Rapid.one_le_reduction _))
    (div_pos (flux_positive x e i) (by norm_num)) (k i) b

def Thermal (x : Zone v.a c 1) (α : Fin 6 → ℝ) (Q : Fin 4 → Measure Book) (ℓ L₀ H₀ : ℝ) :=
  ∀ i : Fin 4, ∀ σ : ℝ, |σ| = 1 →
    let t := Rapid.reduction (α i.castSucc.castSucc)
    Returns (Q i) (core v.pair.R v.pair.z) (range (torusMap v.pair.R v.pair.z))
        ℓ σ (unitFlux x (torusMap v.pair.R v.pair.z) i) t L₀ H₀ ∧
      Returns (Q i) (core v.pair.S v.pair.w) (range (torusMap v.pair.S v.pair.w))
        ℓ σ (unitFlux x (torusMap v.pair.S v.pair.w) i) t L₀ H₀

theorem thermal (h : d.Preserved y r.cells) (p : 0 < L₀) (q : 0 < H₀)
    (g : ∀ i, Process D r.system i (Q i)) (k : Sharp r Q L₀ H₀) (w : Marked r Q) :
    Thermal (v := v) x α Q (SI.light*Λ) L₀ H₀ := by
  intro i σ s
  obtain ⟨a,b⟩ := w i σ s
  exact ⟨torus_returns v.pair.one.emb h.clear.first p q k.inner.counts h (g i) s a,
    torus_returns v.pair.two.emb h.clear.second p q k.outer.counts h (g i) s b⟩

end Orbit.Magnetic.Passage.Rice
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
