/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonBulk
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySheetAcross

/-! # Identification of the field and phase at a stopped sheet -/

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

open Pulse.Discrepancy.Rays
variable {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi)
      (Λ n) (k n) h (δ n) (amp n)}
    {w : Space} {c₀ : Coordinates} {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}
    {b : ℕ → Space} {z ι : ℕ → ℕ} {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g W₁ : SpaceSlots} {Y : ℝ} {α : Fin 6 → ℝ}


theorem Selected.vanish (sel : Selected r y₀ I O c₀ u S C b z G g ι W₁ Y)
    (ref : Ready r y₀ w I O c₀ u)
    (pos : ∀ i, 0 ≤ α i) (law : ∀ i s, 0 < s → rate i s = α i/s^3)
    (fl : L ≤ F) (small : ∀ n, 0 < δ n) (dl : Tendsto δ atTop (𝓝 0))
    (length : 2*τ+2 ≤ Z) (time : τ < S)
    (sample : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b
      (Sensors.radial _ pN F hi) P G z g)
    (initial : ∀ a J, Tendsto (fun n => ∫ w in ball a J ×ˢ univ,
      ‖(r (z n)).w (PlanarCap.shifted (b (z n)) w) - particles x y 1 I O w‖^2 ∂ν)
        atTop (𝓝 0))
    (dyn : Pulse.LocalDynamics (Sensors.radial _ pN F hi) a.p P masses (charges e) rate S L g
      (particles x y 1 I O) (launchProfile v H y₀ I O) (fun _ => H y₀))
    (eq : Common.Equations τ L e g (launchProfile v H y₀ I O) (fun _ => H y₀))
    (tr : ∃ B ≥ 0, Multiplier.Translations u α B) :
    ∃ f : Cone.Box, Common.Consistent c₀ u g W₁ (launchProfile v H y₀ I O)
      (fun _ => H y₀) Y (signal r b z) (Common.interiorPhase c₀ W₁) f ∧
      Common.Vanishing τ (Common.interiorPhase c₀ W₁) f := by
  obtain ⟨f,wedge,good,across⟩ :=
    sel.across ref pos law fl small dl length time sample initial
  have inp : Common.Input c₀ u S (Sensors.radial _ pN F hi) g (particles x y 1 I O)
      (launchProfile v H y₀ I O) (fun _ => H y₀) :=
    ⟨time,rfl,fun p hp => Transfer.Window.outer_plateau _ pN F p
      ((mem_closedBall_zero_iff.mp hp).trans fl),dyn,ref.particles_local,
      fun _ => ref.shield_particles (by linarith [u.pt]),fun _ => (ref.shield_start τ).2⟩
  exact ⟨_,good,Common.vanish c₀ u sample sel.discrepancy sel.family wedge good inp sel.dom
    eq pos law tr across⟩

end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
