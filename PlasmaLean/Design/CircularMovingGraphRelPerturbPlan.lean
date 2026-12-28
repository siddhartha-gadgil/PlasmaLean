/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbLocal
public import PlasmaLean.Design.CircularMovingGraphRelPerturbDevice

/-! # A single observation plan for the entire collar perturbation family -/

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


namespace Device

variable {τ b c ε : ℝ} (d : Device τ b)

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {criterion : ℝ → Set Space → (ℝ → Set Space) → Prop}
    {B : Set Space} {lo hi : ℝ}

/-- The profile is prescribed before choosing the run. The SI observer
works for every such pulse and every certified simultaneous representative.
There is a measured representative of every complete run realizing the
profile, regardless of any possible nonuniqueness. -/
def CollarAt (x : Zone d.a c 1) (y : Zone d.a c 0.9) (ε : ℝ) (P : Parameters)
    (P₀ R N Q L : ℝ) (s : Sensors) (α : Fin 6 → ℝ) (B : Set Space)
    (lo hi C Λ tol : ℝ) (dt : tol ≤ 1)
    (criterion : ℝ → Set Space → (ℝ → Set Space) → Prop) : Prop :=
  let K := MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol
  0 < Λ ∧
  ∃ p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ,
    criterion Λ p.E p.U ∧ p.Accurate d.sharp ∧
    p.Quantified (v:=d.v) d.H ε P P₀ R N Q L s (fun i z => α i/z^3) tol ∧
    ∀ b : Perturb.Profile (Perturb.collar d.v Λ) tol,
      (∃ r : K, r.run.Modulated b dt) ∧
      ∀ z : CompleteRun d.v d.H x y (chargeUnit ε) 10 (by norm_num) P P₀ R N Q L s
        (fun i z => α i/z^3) Λ tol, z.Modulated b dt → ∃ r : K, r.run = z

/-- One positive amplitude is fixed before the scale or profile, after
choosing the reaction settings and measurement sensors. -/
def CollarPulse (x : Zone d.a c 1) (y : Zone d.a c 0.9) (ε : ℝ)
    (criterion : ℝ → Set Space → (ℝ → Set Space) → Prop) : Prop :=
  ∃ B, Regular B ∧ closure B ⊆ core d.v.R d.v.z ∧ ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ u : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧ ∃ C, ∀ S ≥ L, ∀ hS : Rel.Collision.A+7000 ≤ S,
    ∃ tol : ℝ, 0 < tol ∧ ∃ dt : tol ≤ 1, ∀ᶠ Λ : ℝ in atTop,
      d.CollarAt x y ε P P₀ R N Q L (Sensors.radial _ u S hS) α B lo hi C Λ tol dt criterion

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
