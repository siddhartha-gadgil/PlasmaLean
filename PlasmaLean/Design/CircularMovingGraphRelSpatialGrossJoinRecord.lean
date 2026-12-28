/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinReadout

/-! # Complete joined trajectories at arbitrary velocity resolution -/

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

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}

/-- Spatially complete histories. Endpoints use the two parts of the
original net source, without additional exchange. Each one-time mark
is conditional on the unique active window there. These are phase
observations with controlled velocity discrepancy, without a separate
stochastic evolution law for the marked momenta. -/
structure Complete (h : Space → ℝ) (a : ∀ v : S, Segments D y i (g v) v δ)
    (P : Measure (Route S)) : Prop where
  resolution : Windows.Resolved D y i δ S h g a
  joined : Finished h a P
  causal : ∀ᵐ H ∂P, Valid D y i δ g H ∧ first H < last H ∧
    Trajectory D (first H) (last H) (trace H)
  initial : P.map (fun H => (first H,trace H (first H))) = starts D y i h
  terminal : P.map (fun H => (last H,trace H (last H))) = ends D y i h
  stock : ∀ t ∈ I, ∀ U : Set Space, MeasurableSet U →
    P (occupied S t U) = Clock.stock D ((y.u i).moment h) t U
  samples : ∀ t ∈ I, ∀ U : Set (Space × Mark), MeasurableSet U →
    (∫⁻ H, sample y i g t U H ∂P) = ∫⁻ x in D, cloud y i h (t,x) (Prod.mk x ⁻¹' U)
  unique : ∀ t, ∀ᵐ H ∂P, t ∈ Icc (first H) (last H) → ∃! n, Active H t n
  readings : ∀ᵐ H ∂P, ∀ᵐ t ∂volume.restrict (Icc (first H) (last H)),
    ∃! n, Reading y i δ g H t n

theorem complete [Nonempty S] (r : Windows.Resolved D y i δ S h g a) :
    ∃ P, Complete h a P := by
  obtain ⟨P,j⟩ := Splice.glue r
  exact ⟨P,r,j,(valid r j).mono (fun _ q => ⟨q,q.live,q.trajectory⟩),
    completed_starts r j,completed_ends r j,
    fun _ ht _ m => active r j ht m,fun _ ht _ m => samples r j ht m,
    only_one r j,completed_readings r j⟩

theorem cover_nonempty (k : Cover S δ) : Nonempty S := by
  obtain ⟨v,h,_⟩ := k.2 0 0
  exact ⟨⟨v,h⟩⟩

end Gross.Splice

namespace Device
open Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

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


theorem Record.joined (rec : d.Record p o draw E₀ B₀ Z F r) {δ : ℝ} (k : 0 < δ) :
    ∃ S : Finset Space, Cover S δ ∧
      ∀ (i : Fin 4) (h : Space → ℝ), ContDiff ℝ ∞ h → (∀ q, 0 ≤ h q) →
        ∃ (a : ∀ v : S, Segments p.E r.system i (Gross.Windows.weight k i S h v) v δ)
          (P : Measure (Route S)), Gross.Splice.Complete h a P := by
  obtain ⟨S,b,m⟩ := rec.resolved k
  have := cover_nonempty b
  refine ⟨S,b,?_⟩
  intro i h s n
  obtain ⟨a,w⟩ := m i h s n
  exact ⟨a,Gross.Splice.complete w⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
