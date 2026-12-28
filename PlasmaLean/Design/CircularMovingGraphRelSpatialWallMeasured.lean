/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallPassive

/-! # One passive wall observation on the complete canonical family -/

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

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


variable {Λ : ℝ} {s : Sensors}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse PhaseData Spatial Cuts

variable {ε C : ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ}

open PlasmaLean.Contract

/-- A single plan, trajectory family and observation, including canonical
launch representatives for every solution. No assumption of `Plant.Safe`
is made. The recorded wall limits concern the isolated material network. -/
def PassiveAt (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (ε : ℝ) (P : Parameters) (P₀ R N Q L : ℝ) (s : Sensors)
    (rate : Fin 6 → ℝ → ℝ) (W B : Set Space) (lo hi C Λ : ℝ) (draw : ℝ≥0) : Prop :=
  let Z := MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ
  Nonempty Z ∧ Function.Surjective (fun r : {z : Z // z.Canonical} => r.val.run) ∧
  ∃ p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ,
    ∃ o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' W) 10 ε Z,
      ∀ r, o.solves r ∧ o.charge r = r.input.state.charge ∧ o.field r = r.system.E ∧
      p.Readings r (o.history r) ∧ o.kinetics.Matches (o.history r) ∧
      r.Passive draw (o.history r)

/-- On the actual canonical family and grid, both wall readings come
from the passive dynamics. The external cycle draw is left explicit. -/
theorem CanonicalAt.passive {B : Set Space} {lo hi : ℝ}
    (h : CanonicalAt v H x y ε P P₀ R N Q L s rate W B lo hi C Λ)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (sep : WallSeparated v W Λ) (draw : ℝ≥0) :
    PassiveAt v H x y ε P P₀ R N Q L s rate W B lo hi C Λ draw := by
  obtain ⟨pl,p,z,_,k⟩ := h.1
  obtain ⟨o,m⟩ := k (WallNetwork.uniform draw) (WallNetwork.safe draw)
  refine ⟨z,h.surjective,p,o,fun r => ?_⟩
  obtain ⟨e,g,a,b,c,d⟩ := m r
  exact ⟨e,g,a,b,c,b.passive d wall pl sep⟩

/-- One threshold fixed by geometry works for all operational parameters
and all calibrated observations admitted at each larger scale. -/
theorem WallData.passive
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {a : Rel.Kernel.Preparation} {c : ℝ}
      {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9} {ε : ℝ} {P : Parameters}
      {P₀ R N Q L : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ} {B : Set Space} {lo hi C : ℝ},
      CanonicalAt v H x y ε P P₀ R N Q L s rate W B lo hi C Λ →
      ∀ draw : ℝ≥0, PassiveAt v H x y ε P P₀ R N Q L s rate W B lo hi C Λ draw := by
  filter_upwards [wall.separated] with Λ sep a c x y ε P P₀ R N Q L s rate B lo hi C h
  exact h.passive wall sep

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
