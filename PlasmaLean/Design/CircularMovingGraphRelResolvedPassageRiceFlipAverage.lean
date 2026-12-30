/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipPath

/-! # Averaging the path charge in the two time variables -/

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


open Resolved.Maximal
variable {r : Measurement d} {A₀ D₀ U : Set Space} {G : ℝ → Phase → ℝ}
  {a₀ b₀ : I} {s δ η C : ℝ} {χ h : Space → ℝ} {u₀ : Jet Phase}

def billAt (P : Measure Kinetic.Book) (a b : I) (C Δ : ℝ)
    (f : Kinetic.Book → ℝ → ℝ) :=
  C*(∫ z, f z b ∂P) + C*(∫ z, f z a ∂P) +
    (C/Δ)*∫ t in Ioc (a:ℝ) b, ∫ z, f z t ∂P

theorem invoice_mean [IsFiniteMeasure P] {f : Kinetic.Book → ℝ → ℝ}
    (a b : I) (C Δ : ℝ) (m : Monitor f) :
    Integrable (patchInvoice a b C Δ f) P ∧
    (∫ z, patchInvoice a b C Δ f z ∂P) = billAt P a b C Δ f := by
  have i := (m.mean (P:=P) b).const_mul C
  have j := (m.mean (P:=P) a).const_mul C
  have z := m.both (P:=P) a b
  have k := z.integral_prod_left.const_mul (C/Δ)
  refine ⟨(i.add j).add k,?_⟩
  unfold patchInvoice billAt
  have l : Integrable (fun z => C*f z b + C*f z a) P := i.add j
  change Integrable (fun z => C/Δ * ∫ t in Ioc (a:ℝ) b, f z t) P at k
  rw [integral_add l k,integral_add i j,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_integral_swap z]

theorem average_price (reg : Cuts.Regular D) (p : Process D Y i P)
    (m : MeasurableSet A₀) (k : Local u₀ A₀ ℓ) (ab : a₀ ≤ b₀) (e : u₀ ∈ tests Y i)
    (j : Continuous h) (c : ContDiff ℝ ∞ χ) (q : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (pd : 0 < Δ) (nc : 0 ≤ C)
    (w : ∀ᵐ z ∂P, Throughout z (fun x => |u₀.1 x| ≤ C ∧ |u₀.2.1 x| ≤ C/Δ)) :
    (∫ s in Bin.slice a₀ b₀, flow i χ u₀ s ∂Kinetic.occupied D Y i 0 10) ≤
      billAt P a₀ b₀ C Δ (patchGap a₀ A₀ ℓ χ h) := by
  have := p.finite
  obtain ⟨u,r⟩ := Bin.charge_mean reg p ab e j c q
  obtain ⟨x,t⟩ := invoice_mean (P:=P) a₀ b₀ C Δ (watch_gap a₀ m ℓ c.continuous.measurable q j.measurable)
  rw [← r,← t]
  exact integral_mono_ae u x (charge_price reg p m k ab e j.measurable c q pd nc w)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
