/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsEndpoints

/-! # Arbitrarily fine velocity windows on every measured SI pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}

/-- Finite velocity resolution on the actual record. The family
matches all position and momentum observations. The only excess on
the two endpoint measures is the same explicit internal exchange.
The signed source and the vector flux sum exactly. -/
structure Resolved (D : Set Space) (y : SI.System W) (i : Fin 4) (δ : ℝ)
    (S : Finset Space) (h : Space → ℝ) (g : Space → Space → ℝ)
    (a : ∀ v : S, Segments D y i (g v) v δ) : Prop where
  partition : Resolution i δ S h g
  observations : ∀ t ∈ I, ∀ U : Set (Space × Mark), MeasurableSet U →
    ∑ v : S, (a v).observe t U = ∫⁻ x in D, cloud y i h (t,x) (Prod.mk x ⁻¹' U)
  starts : ∑ v : S, (a v).starts =
    Clock.live D ((y.u i).moment h) 0 + Clock.packet D (transfer y i h) 0 10 + exchange D y i S g
  ends : ∑ v : S, (a v).ends =
    Clock.live D ((y.u i).moment h) 10 + Clock.packet D (-transfer y i h) 0 10 + exchange D y i S g
  flux : ∀ t x, ∑ v ∈ S, flow y i (g v) t x = flow y i h t x
  source : ∀ t x, ∑ v ∈ S, transfer y i (g v) t x = transfer y i h t x

theorem Resolution.resolved (r : Resolution i δ S h g)
    (a : ∀ v : S, Segments D y i (g v) v δ) :
    Resolved D y i δ S h g a :=
  ⟨r,fun _ ht _ hu => r.observations a ht hu,r.starts a,r.ends a,r.flux y,r.source y⟩

end Gross.Windows

namespace Device
open Gross.Windows Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

variable {frac joules : ℝ}


theorem Record.resolved (rec : d.Record p o draw E₀ B₀ Z F r) {δ : ℝ} (k : 0 < δ) :
    ∃ S : Finset Space, Cover S δ ∧
      ∀ (i : Fin 4) (h : Space → ℝ), ContDiff ℝ ∞ h → (∀ q, 0 ≤ h q) →
        ∃ a, Resolved p.E r.system i δ S h (Gross.Windows.weight k i S h) a := by
  obtain ⟨S,c⟩ := exists_cover k
  refine ⟨S,c,?_⟩
  intro i h b n
  have l := c.resolve k i b n
  have j (v : S) := (rec.localized (l.smooth v v.property) (l.nonneg v v.property)
    (l.around v v.property)).nonempty
  exact ⟨_,l.resolved (fun v => Classical.choice (j v))⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
