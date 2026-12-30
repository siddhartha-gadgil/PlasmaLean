/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowLower
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowBalance
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBinTarget

/-! # The response bounds distinct visitors to the marked level -/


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
open Gross.Tree Gross.Transition
namespace IntervalTest
variable {Δ δ s : ℝ}

theorem criterion (r₀ : Patch k U) (ck : Smooth k)
    (h : d.Preserved y r.cells) (obs : ObservationDomain v W w Λ A D)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (f : Process D r.system i P)
    (g : Only (r₀.m.localize k.h) (tsupport r₀.η) U (SI.light*Λ))
    (a : Scale t Δ) (q : 0 ≤ C) (win : Icc (s-Δ) (s+Δ) ⊆ I)
    (e : ∀ᵐ z ∂P, Throughout z (fun x =>
      |(signal r₀ r.system i (SI.light*Λ) t Δ).1 x| ≤ C ∧
      |(signal r₀ r.system i (SI.light*Λ) t Δ).2.1 x| ≤ C/Δ))
    (stairs : Stairs ψ κ N)
    (low : ∀ᶠ m in atTop,
      IntegrableOn (displayed r₀ i (SI.light*Λ) t Δ (ψ m))
        (slab (Icc (s-Δ) (s+Δ))) (occupied D r.system i 0 10) →
      E ≤ ∫ z in slab (Icc (s-Δ) (s+Δ)), displayed r₀ i (SI.light*Λ) t Δ (ψ m) z
        ∂occupied D r.system i 0 10) :
    E ≤ 4*C * P.real (Rice.Wait.seen U (SI.light*Λ) Δ s) := by
  have j : s-Δ ≤ s+Δ := (sub_le_self s a.pos.le).trans (le_add_of_nonneg_right a.pos.le)
  refine bin_visitors obs.regular f (signal_mem r₀ ck _ _ _ (one_pos.trans_le a.strength))
    (mul_pos light_pos d.length) q a.pos (win (left_mem_Icc.mpr j)) (win (right_mem_Icc.mpr j))
    e (r₀.m.regular ck.level) g (signal_local _) stairs ?_
  filter_upwards [low] with m p
  have u := balance r₀ ck r h obs o i a stairs m (measurableSet_Icc (a:=s-Δ) (b:=s+Δ))
  exact (p u.1).trans_eq u.2.symm

end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
