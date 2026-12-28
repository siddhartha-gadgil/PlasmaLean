/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroScenarios

/-! # Absorbed power needed at startup on a high-field tube -/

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

open Conduction

variable {ρ A t f₀ : ℝ}


/-- A net exchange law with arbitrary returning power. These rates are
per initial electron. Returning power may depend on position and time. -/
def WithReturn {a : Preparation} {W : Set Space} (r : SI.System W) (x : Zone a c 1)
    (D X H : ℝ → Space → ℝ) (t : ℝ) (z : Space) : Prop :=
  0 ≤ X t z ∧ Gyro.Balance x (fun s => gyroReading r s z - D s z)
    (fun s => X s z) (fun s => H s z) t

/-- No smoothness is assumed on the rates. A necessary lower bound
for returned power plus auxiliary heating holds pointwise almost
everywhere in the tube, for every time in one open interval. -/
theorem Record.startup (rec : d.Record p o draw E₀ B₀ Z F r)
    (tube : MagneticTube d ρ Λ) (he : 0 < ε) (target : 2 < magneticUnit ε * (d.l/2)) :
    ∃ u : ℝ, u ∈ Ioc (0:ℝ) 10 ∧ ∀ t ∈ Ioo 0 u, ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
      ∀ D X H, WithReturn r.system x D X H t z → 1.345 < D t z + H t z := by
  obtain ⟨u,w,h⟩ := rec.gyro_heat tube he (by norm_num) target
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  refine ⟨u,w,?_⟩
  intro t ht
  filter_upwards [h t ht] with z hz
  rintro D X H ⟨nn,a⟩
  have e := hz (fun _ => 1) (fun s => X s z) (fun s => D s z + H s z) le_rfl nn
  apply lt_of_eq_of_lt (by norm_num : (1.345:ℝ) = 0.01 + 4.45*(1*2^2-3.7))
  apply e
  unfold Gyro.Balance at a ⊢
  convert a using 1
  ring

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
