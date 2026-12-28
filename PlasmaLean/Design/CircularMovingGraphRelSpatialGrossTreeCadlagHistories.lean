/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeInterior

/-! # Measured paths with càdlàg momentum at every observed time -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}
variable {u₀ : Tree.Path D}

structure CarriedLife (y : SI.System W) (i : Fin 4) (u : Tree.Path D) : Prop where
  strict : birth u < death u
  cap : ∀ t, carried i u t ∈ closedBall 0 (y.u i).R
  cadlag : IsCadlag (carried i u)
  prior : ∀ t, Tendsto (carried i u) (𝓝[<] t) (𝓝 (before i u t))
  right : ∀ t ∈ Ico (birth u) (death u),
    Tendsto (_root_.slope (walk u) t) (𝓝[>] t) (𝓝 (SI.speed i (carried i u t)))
  left : ∀ t ∈ Ioc (birth u) (death u),
    Tendsto (_root_.slope (walk u) t) (𝓝[<] t) (𝓝 (SI.speed i (before i u t)))

/-- A single law controls all times. Each interior time has a conull
set of paths with a two-sided derivative there. These conull sets may
depend on the time. Momentum uses outgoing values at birth and incoming
values at death. No conditional drift or martingale law is assumed. -/
structure CadlagHistories (D : Set Space) (y : SI.System W) (i : Fin 4)
    (h : Space → ℝ) (R : Measure (Tree.Path D)) : Prop extends RegularPaths D y i h R where
  carried_borel : Measurable (fun z : ℝ × Tree.Path D => carried i z.2 z.1)
  histories : ∀ᵐ u ∂R, CarriedLife y i u
  no_fixed_jumps : ∀ t, ∀ᵐ u ∂R, ContinuousAt (carried i u) t
  occupation : (alive R).map (state i) = phaseLaw D (cloud y i h)
  all_times : ∀ t ∈ I, Slice D y i h R t
  interior : ∀ t ∈ Ioo (0 : ℝ) 10, KinematicAt R i t ∧ PhaseAt D y i h R t ∧
    VelocitySlice D (cloud y i h) t R birth death walk

theorem cadlag_histories (l : Enclosed D y i) (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) :
    ∃ R, CadlagHistories D y i h R := by
  obtain ⟨R,p⟩ := regular_paths l m b
  refine ⟨R,p,carried_meas D i,?_,p.no_jump,p.carried_occupation,
    fun _ e => p.all_slices l e,?_⟩
  · filter_upwards [p.onCap] with u k
    exact ⟨k.strict,k.cap,k.cadlag,k.left_limit,fun _ => k.after,fun _ => k.prior⟩
  intro t j
  have a := p.kineticAt j
  have q := p.interiorPhase l j
  exact ⟨a,q,q.velocity a⟩

end Gross.Tree

namespace Device
open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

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


theorem Record.cadlag_histories (rec : d.Record p o draw E₀ B₀ Z F r)
    (i : Fin 4) {h : Space → ℝ} (m : ContDiff ℝ ∞ h) (b : ∀ v, 0 ≤ h v) :
    ∃ R, Gross.Tree.CadlagHistories p.E r.system i h R :=
  Gross.Tree.cadlag_histories (rec.enclosed i) m b

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
