/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeKinematics

/-! # A single joint-time momentum process for each fixed measured species -/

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

/-- A kinematic, joint-time realization. The momentum is a jointly Borel
function of the same trajectory and time, and its full occupation measure
is prescribed. The definition imposes no martingale problem for a
particular scattering operator. -/
structure Microscopic (D : Set Space) (y : SI.System W) (i : Fin 4)
    (h : Space → ℝ) (R : Measure (Tree.Path D)) : Prop where
  smooth : ContDiff ℝ ∞ h
  nonneg : ∀ p, 0 ≤ h p
  paths : SpatialLaw D ((y.u i).moment h) (Windows.transfer y i h) R birth death walk
  lifetimes : ∀ᵐ u ∂R, birth u < death u
  kinematics : ∀ᵐ u ∂R, ∀ᵐ t ∂volume.restrict (Icc (birth u) (death u)),
    HasDerivAt (walk u) (SI.speed i (momentum i u t)) t
  measurable : Measurable (fun z : ℝ × Tree.Path D => momentum i z.2 z.1)
  marked : (alive R).map (Tree.marked i) = phaseLaw D (cloud y i h)
  velocities : Splice.velocities R birth death walk = measuredVelocities D y i h

theorem microscopic (l : Enclosed D y i) (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) :
    ∃ R, Microscopic D y i h R := by
  obtain ⟨a⟩ := schedules
  obtain ⟨N,L,Q,_,p⟩ := cluster a l m b
  have j := p.spatial l
  exact ⟨Tree.law D Q,m,b,j,j.duration,p.kinematics,momentum_meas i,p.marked,p.velocity⟩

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


theorem Record.microscopic_paths (rec : d.Record p o draw E₀ B₀ Z F r)
    (i : Fin 4) {h : Space → ℝ} (m : ContDiff ℝ ∞ h) (b : ∀ v, 0 ≤ h v) :
    ∃ R, Gross.Tree.Microscopic p.E r.system i h R :=
  Gross.Tree.microscopic (rec.enclosed i) m b

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
