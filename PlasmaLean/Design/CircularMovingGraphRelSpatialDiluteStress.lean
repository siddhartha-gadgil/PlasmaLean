/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteStressSquare

/-! # The reference pressure jump remains the scale for stress changes -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute



open Bath.Burn.Rel.Einstein Grey

variable {tol : ℝ}

variable {τ b c a : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 (Gyro.epsVac/a^2)
      (MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}
open Brightness PhotonCost Device


def StressBound (a : ℝ)
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)
    (η : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) (a^2*10), ∀ X Y : Space, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
    let g := physicalStress r t X Y - physicalStress r 0 X Y
    MemLp g 2 volume ∧
    (∫ z, ‖g z‖^2) / (LaunchSI.size a Λ)^3 ≤ η / (a^2)^2

theorem pressure (pa : 0 < a) (pl : 0 < Λ) (h : r.PressureBound Z) :
    StressBound a r (Z/(SI.light*Λ)) := by
  intro t ht X Y hx hy g
  have k := sq_pos_of_pos pa
  have b := h _ (clock_time k ht) X Y hx hy
  have e : g = (fun z => (a^2)⁻¹ *
      (r.stressSI (t/a^2) X Y - r.stressSI 0 X Y) (back (a^2) z)) := by
    funext z
    simp only [g,Pi.sub_apply,physical_stress_eq,back,mul_sub,zero_div]
  rw [e]
  exact scalar_square k (mul_pos light_pos pl) b

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
