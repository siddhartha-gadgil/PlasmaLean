/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorSampleLimit

/-! # Common realization cap for normal currents on both physical interfaces -/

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


structure NormalLimit (T R C₀ : ℝ) (F : ℕ → ℝ → ℝ)
    (u : Realization T e M P D Z L d par angle H l r₀) : Prop where
  cap : u.C ≤ C₀
  unchanged : Untouched u
  radius : T+1 ≤ R
  support : NormalFan u (R+1)
  limit : Tendsto (fun n => ∫ t in Ioc 0 T, |F n t -
    normalSignal e L (linePhase u.b u.g) t|) atTop (𝓝 0)

/-- The same realization controls the leading normal signal and the full
nonlinear release. The cap is uniform over both entire tori. -/
theorem Growing.normal_limits (ex : Growing r α M P) (short : T ∈ Ioo (0:ℝ) 10)
    (radius : 11 ≤ R) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L) :
    ∃ C₀ ≥ (0:ℝ), ∀ q, ∃ u : Realization T (chargeUnit ε) M P D (R+11) L w.a.p par angle
      (step (components w.Ψ w.i w.v.F q) (components w.Ψ w.i w.v.G q))
      (plasmaSeed x (chargeUnit ε)) (plasmaSeed y (chargeUnit ε)),
      ∃ v : Realization T (chargeUnit ε) M P D (R+11) L w.a.p par angle
        (step (components w.Ψ w.o w.v.G q) (components w.Ψ w.o (w.H+w.v.correction.Y) q))
        (plasmaSeed y (chargeUnit ε)) (vacuumSeed (charges (chargeUnit ε))),
        NormalLimit T R C₀ (fun n => normalColumn (r n) R w.Ψ w.i q) u ∧
        NormalLimit T R C₀ (fun n => normalColumn (r n) R w.Ψ w.o q) v := by
  have ten := short.2.le
  have cap := (SheetRun.cap_le short.1 ten bd.positive).trans large
  obtain ⟨C₀,pc,run⟩ := uniform_realization w.a.p par short.1 ex.shared.start ex.settings.bp
    ex.shared.reach (chargeUnit ε) D (by linarith : (0:ℝ) ≤ R+11) ex.power
  refine ⟨C₀,pc,?_⟩
  intro q
  obtain ⟨a,b,c,d⟩ := PlanarResponse.tangential w q
  have i := incident a b (face_components (device_inner w) (bd.core q))
    (face_components (device_inner w) (bd.inside q))
  have o := incident c d (face_components (device_outer w) (bd.outside q))
    (face_components (device_outer w) (bd.vacuum q))
  have h := ex.shared.inner.fits (inventory x) (chargeUnit ε)
  have k := ex.shared.outer.fits (inventory y) (chargeUnit ε)
  have f := fits_vacuum (charges (chargeUnit ε)) ex.shared.start.le P
  rw [← ex.law] at run
  obtain ⟨u,pu⟩ := run cap h k i
  obtain ⟨v,pv⟩ := run cap k f o
  obtain ⟨a₀,b₀⟩ := prefix_untouched u v ex.shared ex.settings.hc ex.settings.hq
    (by linarith) ex.settings.hl ten
  have length : 2*T+2 ≤ R+11 := by linarith
  have wide : T+1 ≤ R := by linarith
  obtain ⟨au,bv⟩ := prefix_normal (R := R+1) u v ex.shared ex.settings.hc ex.settings.hq
    (by linarith) (by linarith) ex.settings.hl ten
  have size (j : CurvedFace) (x : Space) (h : x ∈ closedBall (0:Space) (1+R)) :
      |⟪x,outward w.Ψ j q⟫| + T ≤ R+11 := by
    have z := abs_real_inner_le_norm x (outward w.Ψ j q)
    unfold outward at z
    rw [norm_neg,(device_inner w).reg.normal_unit,mul_one] at z
    unfold outward
    linarith [mem_closedBall_zero_iff.mp h]
  refine ⟨u,v,⟨pu.le,a₀,wide,au,?_⟩,⟨pv.le,b₀,wide,bv,?_⟩⟩
  · exact normal_column_limit (device_inner w) au wide
      (ex.inner_normal_gap short length (isCompact_closedBall _ _) (size w.i) u)
  exact normal_column_limit (device_outer w) bv wide
    (ex.outer_normal_gap short length (isCompact_closedBall _ _) (size w.o) v)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
