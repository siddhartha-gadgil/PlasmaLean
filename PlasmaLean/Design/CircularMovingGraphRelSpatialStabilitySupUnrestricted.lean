/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupPerformance

/-! # Universal preassignment for the entire relative neutral ball -/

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


/-- At each sufficiently large dilation the survey plans can be made before
choosing any launch. A single complete run per launch and a single instrument
system per trace work for every such plan simultaneously. Every survey has
the coarser budget as well. There is no local plateau or guard assumption. -/
def Unrestricted (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space) (W : Set Space) (ε θ : ℝ) (ha : a.Sharp) : Prop :=
  let e := Spatial.chargeUnit ε
  ∃ B, Regular B ∧ closure B ⊆ core v.R v.z ∧ ∃ d₀ D₀ : ℝ, 0 < d₀ ∧ d₀ < D₀ ∧
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Mild.Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧ ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∃ D K M F₀ : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ 0 ≤ M ∧ ∀ η : ℝ, 0 < η →
    ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ A : ℝ, ∀ᶠ Λ : ℝ in atTop,
      (∃ q : Survey v W B d₀ D₀ Λ, q.Sweeps) ∧
      (∀ q : Survey v W B d₀ D₀ Λ, q.Sweeps → A < volume.real (q.Z (resolutionCut Λ)) ∧
        ∃ (q' : Survey v W B d₀ D₀ Λ) (b : Space), Planned q q' b) ∧
      ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      ∀ {amp : ℝ} {w' : Total}, amp ∈ Icc (0:ℝ) σ → Stability.Neutral (charges e) amp w w' →
      ∃ u : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L
          (Sensors.radial _ d F hi) (fun i s => α i/s^3) Λ amp,
        (∀ n, (u.run n).w = w') ∧ Pair u (D*amp^2) ∧
        (∃ f, Traced u f) ∧ ∀ f, Traced u f → Both u f (K*Λ^3*amp^2+M*Λ^2) ∧
          (∀ t ∈ Icc (0:ℝ) 10, |released v Λ a.p P f t - target v x y t| < η) ∧
          Every.EnergyBalance a.p P f (u.run 0).w (u.run 0).u₀ (H ∘ Dilation.back Λ) u.J ∧
          rel amp (pulseVolume v) (electrons f Λ) ∧ rel amp (referenceHeat v x y) (heat f Λ) ∧
          Absorbed Λ f (released v Λ a.p P f 10) ∧
          ∃ σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W), Instrumented u W f σ F₀ ∧
          ∀ q' : Survey v W B d₀ D₀ Λ, ∀ p : Burn.Operating.Plant, p.Safe →
          ∃ l, Logged q' σ a.p P f ε amp p l ∧ Budgeted q' θ u ha l ∧
            ∀ (q : Survey v W B d₀ D₀ Λ) (b : Space), q.Sweeps → Planned q q' b →
              Successful q' x y ha l

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
