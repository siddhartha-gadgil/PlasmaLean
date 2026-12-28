/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarProbeCost

/-! # Passage of the rotated face probes to the kinetic current signal -/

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
open Rel.Transfer (Sensors)
open Fields MaxwellGroup RelJump CoilControl
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open Pulse.Discrepancy.Comparison SheetRun
open PlanarCap (insidePlane)
open scoped NNReal

variable {amp Λ δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    {s : Sensors} {T₀ P₀ R₀ N Q τ b c : ℝ} {p₀ : 0 ≤ T₀}
    {meas : ∀ i, Measurable (angle i)}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9} {q : AnglePoint}

open PlanarCap Pulse
open Rel.Transfer.Sensors (shift)
variable {p : Space} {I O : Set Space} {B : ℝ → Space} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A+T₀*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F} {S C₀ : ℝ}

variable {r : ∀ n, StoppedRun w.v w.H x y e T₀ p₀ par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
      (Λ n) (k n) meas (δ n) (amp n)}
    {u : Realization T e M P D Z L w.a.p par angle B l r₀}

open Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell

theorem Expanding.presented (ex : Expanding r ε α S M P) (short : T ∈ Ioo 0 S) :
    ∀ᶠ k in atTop, Presented T e L (r k).f := by
  obtain ⟨_,bd⟩ := ex.bounds
  obtain ⟨ct,pr,_⟩ := cube_rates ex.power ex.law L
  obtain ⟨_,_,_,s⟩ := StoppedRun.sample bd r ex.unit ex.thin ct pr ex.small ex.pl
    (short.1.trans short.2) ex.reach 0
  filter_upwards [ex.reach T short.2] with n hn using Opening.presented s hn e

theorem Expanding.probe {Ψ : Space ≃ₜ Space} {j : CurvedFace}
    (ex : Expanding r ε α S M P) (short : T ∈ Ioo 0 S) (a : PhysicalFace Ψ j)
    (gap : Tendsto (fun k => projectedGap e L T (closedBall 0 (1+T))
      (Λ k • movedPoint Ψ j q) (secondAxis Ψ j q) (outward Ψ j q)
      (r k).f (normalCurrent u)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ t in Ioc 0 T, |probeCurrent T e L (Λ k) (r k).f Ψ j q t -
      Opening.signal e L (linePhase u.b u.g) t|) atTop (𝓝 0) := by
  obtain ⟨C,_,bd⟩ := disk_bounded
  have l := gap.const_mul C
  rw [mul_zero] at l
  refine squeeze_zero' (.of_forall fun k => integral_nonneg fun t => abs_nonneg _) ?_ l
  filter_upwards [ex.presented short] with k present using probe_cost present a (Λ k) q u (bd _ _ _)

theorem device_inner (w : Device τ b) : PhysicalFace w.Ψ w.i :=
  ⟨w.wall.reg,_,_,w.v.dom.inner,w.wall.first⟩

theorem device_outer (w : Device τ b) : PhysicalFace w.Ψ w.o :=
  ⟨w.wall.reg,_,_,w.v.dom.outer,w.wall.last⟩

private theorem wide {Ψ : Space ≃ₜ Space} (reg : RegularMove Ψ) (j : CurvedFace)
    (q : AnglePoint) (length : 2*T+2 ≤ Z) :
    ∀ x ∈ closedBall (0:Space) (1+T), |⟪x,outward Ψ j q⟫| + T ≤ Z := by
  intro x hx
  have a := abs_real_inner_le_norm x (outward Ψ j q)
  rw [outward,norm_neg,reg.normal_unit,mul_one] at a
  rw [outward]
  linarith [mem_closedBall_zero_iff.mp hx]

/-- The three-dimensional inner probe converges in L¹ in time to the
instantaneous transverse current of the prescribed column. -/
theorem Expanding.inner_probe (ex : Expanding r ε α S M P)
    (short : T ∈ Ioo 0 S) (ten : T ≤ 10) (length : 2*T+2 ≤ Z)
    (u : Realization T e M P D Z L w.a.p par angle
      (step (components w.Ψ w.i w.v.F q) (components w.Ψ w.i w.v.G q))
      (plasmaSeed x e) (plasmaSeed y e)) :
    Tendsto (fun k => ∫ t in Ioc 0 T,
      |probeCurrent T e L (Λ k) (r k).f w.Ψ w.i q t -
        Opening.signal e L (linePhase u.b u.g) t|) atTop (𝓝 0) :=
  ex.probe short (device_inner w) (ex.inner_gap short ten length (isCompact_closedBall _ _)
    (wide w.wall.reg w.i q length) u)

/-- The three-dimensional outer probe converges in L¹ in time to the
instantaneous transverse current of the prescribed column. -/
theorem Expanding.outer_probe (ex : Expanding r ε α S M P)
    (short : T ∈ Ioo 0 S) (ten : T ≤ 10) (length : 2*T+2 ≤ Z)
    (u : Realization T e M P D Z L w.a.p par angle
      (step (components w.Ψ w.o w.v.G q) (components w.Ψ w.o (w.H+w.v.correction.Y) q))
      (plasmaSeed y e) (vacuumSeed (charges e))) :
    Tendsto (fun k => ∫ t in Ioc 0 T,
      |probeCurrent T e L (Λ k) (r k).f w.Ψ w.o q t -
        Opening.signal e L (linePhase u.b u.g) t|) atTop (𝓝 0) :=
  ex.probe short (device_outer w) (ex.outer_gap short ten length (isCompact_closedBall _ _)
    (wide w.wall.reg w.o q length) u)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
