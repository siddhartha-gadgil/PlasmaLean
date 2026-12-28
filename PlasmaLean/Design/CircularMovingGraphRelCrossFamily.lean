/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossGain

/-! # One protected volume for all the measurements at a given scale -/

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
open scoped ContDiff ENNReal


namespace Device


open Conduction

variable {τ b ρ Λ M : ℝ} {d : Device τ b}


open Grey PhotonCost


/-- Charge gross incoming light at every time, for every calibrated
record in the experiment. The production numerator counts only
reactions in the control region. -/
def Accounted (d : Device τ b) (ρ Λ M χ A : ℝ) (D : Set Space) : Prop :=
  ∃ G : Space → ℝ, ∃ env : MagneticEnvelope d Gyro.epsVac ρ Λ M G, ∃ pχ : 0 < χ,
    ∀ {c : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}
    {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 Gyro.epsVac
      (MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}, P.c = c → P.q = 0.01 → d.Record p o draw E₀ B₀ Z F r →
      let T := Dilation.back (SI.light*Λ) ⁻¹' D
      let m := Grey.medium x.control pχ env.continuous
      let u := fun t => localInput r.system x m χ t T
      let j := cumulative r.cells (Operation.events d.a.p P) T 10
      (0 < u 10 ∧ 819.9/50.1 < 17589*j/u 10 ∧ 17589*j/u 10 < Rel.Q*j/u 10) ∧
      ∀ t ∈ Retain.I,
        u t ∈ Ico (volume.real T * 50) (volume.real T * 50.1) ∧
        ∀ lit out, directed r.system x χ t T lit out / volume.real T ∈
          Icc 0 (2*A*(32*χ+52*χ^2)*t/(volume.real D*Λ))

theorem gross_family {D : Set Space} {A χ : ℝ} (pρ : 0 < ρ) (w : ControlVolume ρ D A)
    (runs : ∀ᶠ Λ in atTop, d.Radiant ρ Λ M ∧ d.Assisted ρ Λ M)
    (pχ : 0 < χ) (cost : 64*M*χ < 0.1) :
    ∀ᶠ Λ in atTop, d.Radiant ρ Λ M ∧ d.Assisted ρ Λ M ∧ d.Accounted ρ Λ M χ A D := by
  filter_upwards [runs,w.gross_small pρ pχ (sub_pos.mpr cost)] with Λ hr h
  obtain ⟨G,env,_⟩ := hr.1
  refine ⟨hr.1,hr.2,G,env,pχ,?_⟩
  intro c x y P P₀ R N Q L C tol s α r B lo hi E₀ B₀ Z F p o draw hc hq rec T m u j
  refine ⟨rec.gain_with_inward_light env pχ w h.1 hc hq (h.2 10 (by norm_num)),?_⟩
  intro t ht
  exact ⟨rec.including_imports env pχ w h.1 ht (h.2 t ht),fun lit out =>
    ((rec.two_sided env pχ w h.1 ht lit).2 out).1⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
