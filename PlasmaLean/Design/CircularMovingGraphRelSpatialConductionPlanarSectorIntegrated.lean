/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorColumns

/-! # Unit mass sector response over the whole torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}

variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}


variable {ρ : ℝ} (p : SectorProfile ρ) (β γ : ℝ)

def sectorSum (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (R t : ℝ) := ∫ q, sectorPair p β γ r R q t ∂angles.prod angles

theorem Growing.sector_columns (ex : Growing r α M P) (short : T ∈ Ioo (0:ℝ) 10)
    (radius : 11 ≤ R) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L) (he : chargeUnit ε ≠ 0) :
    ∃ C : ℝ, ∃ g : ℝ → ℝ,
      Reading T C (launchImpulse w x y (chargeUnit ε) 1 0)
        (fun n => sectorSum p β γ (r n) R) g := by
  obtain ⟨K,pK,u⟩ := ex.weighted_columns p β γ short radius bd large
  choose g b using u
  obtain ⟨U,pU,f⟩ := sectorSpeed_bound p β (device_inner w)
  obtain ⟨S,pS,k⟩ := sectorSpeed_bound p γ (device_outer w)
  let B := densityCap ε par N L * volume.real (Icc (-R) R)
  have h : 0 ≤ U*K+S*K := by positivity
  rw [← sector_period w x y p β γ he]
  refine ⟨_,full_angular_reading (J:=U*B+S*B) short.1 h b (fun n => sectorPair_meas p β γ (r n) R)
    ?_ ?_⟩
  · intro n q hq t
    have a₁ := meterColumn_bound (r n) (device_inner w) R q t
    have a₂ := meterColumn_bound (r n) (device_outer w) R q t
    rw [Real.norm_eq_abs] at a₁ a₂
    unfold sectorPair
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sectorSpeed_nonneg p β w.Ψ w.i q),
      abs_of_nonneg (sectorSpeed_nonneg p γ w.Ψ w.o q)]
    exact add_le_add (mul_le_mul (f q hq) a₁ (abs_nonneg _) pU)
      (mul_le_mul (k q hq) a₂ (abs_nonneg _) pS)
  intro q hq
  exact add_le_add (mul_le_mul_of_nonneg_right (f q hq) pK)
    (mul_le_mul_of_nonneg_right (k q hq) pK)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
