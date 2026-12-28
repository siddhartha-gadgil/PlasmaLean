/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformSheet
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformHigh

/-! # Uniform high momentum tails for stopped runs near a plasma sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Average (Spacetime)
variable {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
namespace SheetRun
variable {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C : ℝ} {S : ℝ} {a₀ : Space} {R' T' : ℝ} {I O : Set Space} {y₀ : Space}

open Pulse.Discrepancy.Comparison Column.Change

open Pulse.Discrepancy.Rays
variable {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi)
      (Λ n) (k n) h (δ n) (amp n)}
    {w : Space} {c₀ : Coordinates} {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}
    {b : ℕ → Space} {z ι : ℕ → ℕ} {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g W₁ : SpaceSlots} {Y : ℝ} {α : Fin 6 → ℝ}



theorem Bulk.high (bulk : Bulk r c₀ u G b z ι)
    (sample : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b
      (Sensors.radial _ pN F hi) P G z g)
    (bound : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (pl : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (unit : ∀ n, (k n).UnitAt (ε n)) (pd : ∀ n, 0 < δ n)
    (mono : StrictMono ι) (short : τ ∈ Ico 0 S) (pos : 0 ≤ L)
    {X J : Set Space} (cp : IsCompact X) (mj : MeasurableSet J)
    (sub : ∀ x ∈ J, closedBall x τ ⊆ X) (width : ∀ x ∈ X, |c₀.axial x|+τ ≤ Z)
    (j : Fin 6) {Pcut : ℝ}
    (off : ∀ᵐ x ∂region τ X, ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L),
      Pcut < ‖p‖ → c₀.phase u j x p = 0)
    (η : ℝ) (pη : 0 < η) :
    ∀ᶠ n in atTop, ∀ᵐ y ∂volume.restrict (J ×ˢ Icc 0 τ),
      (∫ w in ball y.1 y.2, ∫ p in closedBall (0:Space) L \ closedBall 0 Pcut,
        |aligned (fun n => (r n).time) G b z j (ι n)
          (WithLp.toLp 2 (y.2-‖w-y.1‖,w)) p|) ≤ η := by
  have v := (bulk X cp width).2 j
  filter_upwards [bulk.lateral sample bound wall pt pl sg large unit pd mono short pos cp mj sub
    width j η pη] with n hn
  have d := Uniform.high_trace (H:=Function.uncurry (c₀.phase u j)) mj sub
    (sample.observations.joint j (ι n)) (v.meas n) (v.int n) off
  filter_upwards [d,hn] with y hy hy'
  exact hy.trans ((le_abs_self _).trans hy')

end SheetRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
