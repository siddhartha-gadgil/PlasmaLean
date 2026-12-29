/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteStoreReservoir

/-! # Controller storage and photon emission in the physical vessel -/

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


open Distributed RelBackground

namespace Store

/-- Energy in joules. The Maxwell offset is either zero or the static
coil field of the same solution in the reference Hilbert space. -/
def storedJ (a : ℝ)
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3)
      d.W C Λ tol) (A : MaxwellGroup.State) (t : ℝ) :=
  (a^2)^2 * (jouleUnit * Every.stored (r.run.run 0).u₀ A r.run.J r.cells (t/a^2))

/-- Total capacity is finite for each pulse. Photon emission is counted
separately from the integrated controller extraction. -/
def Inventory (a : ℝ)
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3)
      d.W C Λ tol) : Prop :=
  ∀ Δ : ℝ, 0 < Δ →
    let k := a^2
    let D := region k (wallSourceRegion d.v Λ)
    let M := provision P Δ / k
    let q := channel k (k⁻¹^2) (controller d.a.p P r.cells)
    let f := channel k (k⁻¹^2) r.input.powers.rad
    let θ := Distributed.temperature D q M
    Reservoir (k*10) D q M Δ θ ∧
    (∫ z, Distributed.capacity D M z) ≤ (Device.LaunchSI.size a Λ)^3 * volume.real d.W * M ∧
    (∀ t ∈ Icc 0 (k*10), Integrable (Distributed.gain D f t) ∧
      (∫ z, Distributed.gain D f t z) = (∫ s in (0:ℝ)..t, ∫ z, f s z)) ∧
    ∃ w : MemLp (d.H ∘ Dilation.back Λ) 2 volume, ∀ A : MaxwellGroup.State,
      A = 0 ∨ A = coilState w → ∀ t ∈ Icc (0:ℝ) (k*10),
        storedJ a r A t + (∫ z, Distributed.gain D f t z) + (∫ z, Distributed.excess D M θ t z) =
          storedJ a r A 0

theorem inventory (ha : 0 < a) (pl : 0 < Λ) (b : d.Heat r) : Inventory a r := by
  intro Δ pd k D M q f θ
  obtain ⟨_,cap,h,m,w,g⟩ := b Δ pd
  have pk : 0 < k := pow_pos ha _
  have z := reservoir pk h m
  refine ⟨z,?_,fun _ ht => energy_total pk (channels r pl).1 ht,w,?_⟩
  · dsimp only [D,M]
    rw [capacity_total pk h]
    refine (mul_le_mul_of_nonneg_left cap (sq_nonneg k)).trans_eq ?_
    change _ = (k*(SI.light*Λ))^3 * volume.real d.W * (provision P Δ/k)
    field_simp
  intro A hA t ht
  have u := g A hA _ (clock_time pk ht)
  rw [absorbed_eq h pd] at u
  have temp : ∀ x, Distributed.excess D M θ t x = Distributed.gain D q t x := z.balance t
  rw [funext temp]
  dsimp only [storedJ,D,f,q]
  rw [gain_total pk,gain_total pk,zero_div]
  have v := congrArg (fun y : ℝ => k^2*y) u
  have back : ∀ x y z : ℝ, k^2*x + k^2*y + k^2*z = k^2*(x+y+z) :=
    fun x y z => by ring
  exact (back _ _ _).trans v

end Store

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
