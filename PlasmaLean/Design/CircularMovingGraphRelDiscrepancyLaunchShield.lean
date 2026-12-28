/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedShield
public import PlasmaLean.Design.CircularMovingGraphRelColumnRealize
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRun
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubePrefix
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLaunchReference
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # Planar reference at any stopped sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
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

variable {w : Space} {c₀ : Coordinates}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n)}
    {p₁' : Inventory x} {p₂' : Inventory y}


namespace Ready
variable {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}
    (ref : Ready r y₀ w I O c₀ u) {J : Set Space}

include ref

theorem shield_start (T₀ : ℝ) :
    (∀ᵐ z ∂volume.restrict J, |c₀.axial z| < T₀+2 → readE (launchProfile v H y₀ I O z) = 0) ∧
    (∀ᵐ z ∂volume.restrict J, |c₀.axial z| < T₀+2 → readB (launchProfile v H y₀ I O z) + H y₀ =
      c₀.O.symm (B (c₀.axial z))) := by
  refine ⟨ae_of_all _ fun z _ => read_electric _,ae_of_all _ fun z _ => ?_⟩
  rw [ref.magnetic,c₀.O.symm_apply_apply]
  exact congrArg (· + H y₀) (read_magnetic _)

theorem shield_particles {T₀ : ℝ} (length : T₀+2 ≤ Z) :
    ∀ᵐ z, z ∈ J ∩ Function.support (Rays.shield c₀ T₀) →
      ∀ᵐ p ∂Species.μ, particles x y 1 I O (z,p) =
        rotate c₀.O (lineLaunch l₀ r₀ Z (c₀.axial z)) p := by
  have m := ref.agree.2.2 (J ∩ Function.support (Rays.shield c₀ T₀))
    (fun _ hx => (Rays.shield_support c₀ T₀ hx.2).le.trans length) univ
  filter_upwards [m] with z hz h
  apply all_species_ae
  intro i
  have j := c₀.O.measurePreserving.quasiMeasurePreserving.ae
    (Translate.seedProfile_ae l₀ r₀ Z i (c₀.axial z))
  filter_upwards [j,hz h i,rotate_slot c₀.O (lineLaunch l₀ r₀ Z (c₀.axial z)) i]
    with p hp eq rot
  rw [rot,eq (mem_univ p)]
  exact hp.symm

theorem particles_local (ρ : ℝ) :
    MemLp (particles x y 1 I O) 2 (Species.ν.restrict (ball 0 ρ ×ˢ univ)) :=
  Pulse.Sample.initial_particles x y 1 ref.agree.1 ref.agree.2.1 ρ

end Ready
end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
