/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeFuelFlux

/-! # Billing separate interior and exterior costs per unit volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



/-- A billed region can receive full credit (inside) or no credit (outside).
Neither coefficient contains an error from finite angular relaxation. -/
def Regional (d : Loaded b W S w Λ) (L : ℝ) {F : ℝ}
    (hi : Rel.Collision.A+7000 ≤ F) (D : Set Space) (I O : ℝ) :=
  ∃ H > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
    (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
      let A₀ := alphaEnergy v.a.p r.cells D t
      let R₀ := Stability.burn v.a.p b.P r.cells D t
      A₀ ≤ (O * volume.real D + η)*t ∧
      A₀ - 3500 * R₀ ≤ (I * volume.real D + η)*t

theorem Controlled.fuel_billed (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) {N : ℝ} (v₀ : FuelLimit d N) (m : MeasurableSet D) (n : volume D ≠ ⊤) :
    Regional d L hi D (400*pairCeiling N) (3900*pairCeiling N) := by
  obtain ⟨H,u,R,r,g⟩ := c.fuel_flux h f v₀ n
  obtain ⟨J,_,z⟩ := Inventory.birth_budget_rate m n c h f
  let M := 1 + 3900 * R
  have a : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have e := zero_lt_one.trans_le a
  refine ⟨max H J*M^2,mul_pos (lt_max_of_lt_left u) (pow_pos e _),?_⟩
  intro η i α b₀ l K x t j
  have s : η/M ∈ Ioc (0:ℝ) 1 := ⟨div_pos i.1 e,(div_le_self i.1.le a).trans i.2⟩
  have o (k) (q : k ≠ (5:Fin 6)) : max H J / (η/M)^2 ≤ α k := by
    rw [div_pow,div_div_eq_mul_div]
    exact l k q
  have y := g _ s α b₀ (fun i q => (div_le_div_of_nonneg_right
    (le_max_left ..) (sq_nonneg _)).trans (o i q)) x
  have k := (z _ s α b₀ (fun i q => (div_le_div_of_nonneg_right
    (le_max_right ..) (sq_nonneg _)).trans (o i q)) x t j).trans
      (add_le_add_left (Inventory.born_le x D j) _)
  have w : Stability.burn v.a.p b.P x.cells D t ≤
      (pairCeiling N * volume.real D + R*(η/M))*t := by
    let B := pairCeiling N * volume.real D + R*(η/M)
    rw [Stability.burn,show B*t = ∫ _ in (0:ℝ)..t, B by
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] ]
    exact intervalIntegral.integral_mono_on j.1 (meter_interval x (Operation.events_meter _ b.box) j D)
      intervalIntegrable_const (fun t u => y t ⟨u.1,u.2.trans j.2⟩)
  have k₀ := congrArg (· * t) (div_mul_cancel₀ η e.ne')
  change η/M*M*t = η*t at k₀
  have v := mul_nonneg (mul_nonneg r s.1.le) j.1
  unfold M at k₀
  constructor <;> linarith only [k,w,k₀,v]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
