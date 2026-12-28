/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelUnifiedUniform
public import PlasmaLean.Design.CircularMovingGraphRelUnifiedPoint

/-! # A common magnetic field for the transform and all survey tests -/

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


open Pulse SheetRun Cuts PhaseData Contract Rel.Transfer
open Conduction Conduction.PlanarResponse.Opening MeteredRun

namespace Stability

variable {τ β c ε θ γ width ξ : ℝ}
    {dev : Device τ β} {x : Rel.Kernel.Zone dev.a c 1} {y : Rel.Kernel.Zone dev.a c 0.9}


/-- For each measured trace there is a *single* SI system for all surveys.
For the layer-supported moment-preserving subclass, that very system is
fixed pointwise on the protected core, realizes the launch equilibrium,
meets the sharp current and response tests and admits the full operating
record on the two marked cuts for any prescribed external draw. -/
def Unified (dev : Device τ β)
    (x : Rel.Kernel.Zone dev.a c 1) (y : Rel.Kernel.Zone dev.a c 0.9)
    (ε θ width ξ γ : ℝ) : Prop :=
  let e := Spatial.chargeUnit ε
  ∃ B, Regular B ∧ closure B ⊆ core dev.v.R dev.v.z ∧ ∃ d₀ D₀ : ℝ, 0 < d₀ ∧ d₀ < D₀ ∧
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Mild.Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 < α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧
    ∃ C E₀ B₀ Z F₁ : ℝ, 0 ≤ E₀ ∧ 0 ≤ B₀ ∧ 0 ≤ Z ∧ 0 ≤ F₁ ∧
    ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∃ D K M F₀ : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ 0 ≤ M ∧ ∀ η : ℝ, 0 < η →
    ∀ (m : BodyMask dev) {ρ : ℝ} (p : SectorProfile ρ) (φ : ℝ) (a : MeridionalForm dev),
    ∀ δ > (0:ℝ), ∀ᶠ T in 𝓝[>] (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ A : ℝ, ∀ᶠ Λ : ℝ in atTop,
      0 < Λ ∧ Nonempty (Survey dev.v dev.W B d₀ D₀ Λ) ∧
      (∀ q : Survey dev.v dev.W B d₀ D₀ Λ, A < volume.real (q.Z (resolutionCut Λ))) ∧
      ∃ (A₀ : Set Space) (lo hi' : ℝ),
      ∃ plan : PulsePlan x y (core dev.v.R dev.v.z) (core dev.v.S dev.v.w)
          dev.W A₀ lo hi' C Λ, dev.markedCuts Λ plan.E plan.U ∧
      ∃ w u₀, Initialized dev.v dev.H x y e 1 P.A P₀ R Λ w u₀ ∧
      CollarLaunch dev.v x y e Λ 0 w w ∧
      (∀ amp ∈ Ioc (0:ℝ) σ, ∃ w' : Total, w' ≠ w ∧ CollarLaunch dev.v x y e Λ amp w w') ∧
      (∀ amp ∈ Icc (0:ℝ) σ, ∀ b : Perturb.Profile (Perturb.collar dev.v Λ) amp,
        ∀ db : amp ≤ 1, CollarLaunch dev.v x y e Λ amp w (b.modulate db w)) ∧
      ∀ {amp : ℝ} {w' : Total}, amp ∈ Icc (0:ℝ) σ → Stability.Neutral (charges e) amp w w' →
      ∃ u : CompleteRun dev.v dev.H x y e 10 (by norm_num) P P₀ R N Q L
          (Sensors.radial _ d F hi) (fun i s => α i/s^3) Λ amp,
        (∀ n, (u.run n).w = w') ∧ Pair u (D*amp^2) ∧
        (∃ f, Traced u f) ∧ ∀ f, Traced u f → Both u f (K*Λ^3*amp^2+M*Λ^2) ∧
          (∀ t ∈ Icc (0:ℝ) 10, |released dev.v Λ dev.a.p P f t - target dev.v x y t| < η) ∧
          Every.EnergyBalance dev.a.p P f (u.run 0).w (u.run 0).u₀ (dev.H ∘ Dilation.back Λ) u.J ∧
          rel amp (pulseVolume dev.v) (electrons f Λ) ∧ rel amp (referenceHeat dev.v x y) (heat f Λ) ∧
          Absorbed Λ f (released dev.v Λ dev.a.p P f 10) ∧
          ∃ σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' dev.W),
          (Instrumented u dev.W f σ C ∨ Instrumented u dev.W f σ F₀) ∧
          (∀ q' : Survey dev.v dev.W B d₀ D₀ Λ, ∀ p : Burn.Operating.Plant, p.Safe →
            ∃ l, Logged q' σ dev.a.p P f ε amp p l ∧ Budgeted q' θ u dev.sharp l ∧
              Successful q' x y dev.sharp l) ∧
          (CollarLaunch dev.v x y e Λ amp w w' →
            ∃ z : MeteredRun dev.v dev.H x y ε P P₀ R N Q L (Sensors.radial _ d F hi)
              (fun i s => α i/s^3) dev.W C Λ amp,
              z.run = u ∧ z.cells = f ∧ z.system = σ ∧
              dev.Marked plan E₀ B₀ Z F₁ z ∧ AllReadings z width ξ γ ∧
              Conduction.Sections.PointReadings z ξ γ ∧
              Conduction.PlanarResponse.Opening.Signals z m p φ a δ T)

end Stability


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
