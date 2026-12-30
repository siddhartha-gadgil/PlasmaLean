/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankDisintegration

/-! # Directional and pooled return laws with the same comparison constants -/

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

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

structure Directed (P : Measure Kinetic.Book) (A U : Set Space) (i : Fin 4)
    (ℓ a B C δ Z : ℝ) : Prop extends ReturnLaw P A U i ℓ a B C δ Z where
  one_way : ∀ σ, |σ| = 1 → dirTraffic P A σ = Z*ℓ^2
  bill : ∀ σ, |σ| = 1 → 1 ≤ a*δ → DirBill P A σ ℓ a B C δ
  band : ∀ σ, |σ| = 1 → 1 ≤ a*δ → ∀ r ∈ Ioc (0:ℝ) δ, DirBand P A σ ℓ a B C r

variable {B C H δ₀ δ a Z₀ : ℝ} {U : Set Space}

theorem Directed.means (h : Directed P A U i ℓ a B C δ Z₀) (s : |σ| = 1) (p : 1 ≤ a*δ)
    {w : ℝ} (v : w ∈ Icc (0:ℝ) 1) :
    0 < dirTraffic P A σ - w * dirLag P A σ 10 ∧ dirMean P A σ w ∈
      Icc (Real.sqrt δ / B^2/C/Real.sqrt a) (20*C*B^2/Real.sqrt a) :=
  (h.bill σ s p).normalized h.size (zero_lt_one.trans h.lower) h.upper
    (pos_of_mul_pos_left (zero_lt_one.trans_le p) h.range.1.le) v

theorem Directed.fractions (h : Directed P A U i ℓ a B C δ Z₀) (s : |σ| = 1) (p : 1 ≤ a*δ)
    {w r : ℝ} (v : w ∈ Icc (0:ℝ) 1) (q : r ∈ Ioc (0:ℝ) δ) :
    dirFraction P A σ w r ∈ Icc
      ((1/B^2)/C/Real.sqrt (max 1 (a*r))) (C*B^2/Real.sqrt (max 1 (a*r))) :=
  (h.band σ s p r q).normalized (h.bill σ s p) h.size
    (zero_lt_one.trans h.lower) h.upper v

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
