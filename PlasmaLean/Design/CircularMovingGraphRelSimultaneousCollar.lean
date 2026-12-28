/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSimultaneousMetered

/-! # Local moment-preserving launch changes inside the neutral class -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


variable {w w' : Total} {u₀ : MaxwellGroup.State}

/-- A neutral relative change supported in the launch layers, with just
the stated moment equalities. No angular ansatz is required. -/
structure CollarLaunch (v : TraceVacuum l j A₀ B₀ D₀ E₀)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (e Λ tol : ℝ) (w w' : Total) : Prop where
  neutral : Neutral (charges e) tol w w'
  near : Perturb.Near (Perturb.collar v Λ) tol w w'
  moments : ∀ᵐ z ∂volume, Perturb.InitialPiece (atPoint w' z) x y
    (scaledInner v Λ) (scaledOuter v Λ) z

theorem collar_launch (init : Initialized v H x y e 1 M P₀ R Λ w u₀)
    (b : Perturb.Profile (Perturb.collar v Λ) tol) (db : tol ≤ 1) :
    CollarLaunch v x y e Λ tol w (b.modulate db w) := by
  have h := b.near db w
  exact ⟨⟨h.mono (subset_univ _) le_rfl,(b.start db init.1.1 init.2.1).neutral⟩,h,
    b.initial_piece (u:=fun _ => atPoint (b.modulate db w)) db init.2.1
      (ae_of_all _ fun _ => rfl)⟩

theorem nominal_launch (init : Initialized v H x y e 1 M P₀ R Λ w u₀) :
    CollarLaunch v x y e Λ 0 w w := by
  have j := collar_launch init
    (Perturb.Profile.localized (Perturb.collar_meas v Λ) le_rfl) zero_le_one
  rwa [j.neutral.rigid] at j

theorem changed_launch (init : Initialized v H x y e 1 M P₀ R Λ w u₀)
    (inner : (core v.R v.z).Nonempty) (pl : 0 < Λ) (pos : 0 < tol) (db : tol ≤ 1) :
    ∃ w' : Total, w' ≠ w ∧ CollarLaunch v x y e Λ tol w w' :=
  ⟨_,Perturb.Profile.collar_ne pl inner pos db init.2.1,collar_launch init _ db⟩

theorem nominal_base (init : Initialized v H x y e 1 M P₀ R Λ w u₀)
    (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol) (n : ℕ) :
    (r.run n).base = w := by
  apply Lp.ext
  exact (Perturb.datum_ae (r.run n).nominal.2.1).trans (Perturb.datum_ae init.2.1).symm

end Stability


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
