/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorVolume

/-! # A single normal current envelope valid on every perturbation sequence -/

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


/-- Fix the planar kinetic cap before any spatial scale, budget, angular
profile, release or sequence of vanishing launch perturbations. -/
theorem Prepared.common_normal_envelopes (prep : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α)
    (short : T ∈ Ioo (0:ℝ) 10) (radius : 11 ≤ R) :
    ∃ B ≥ (0:ℝ), ∀ {scale budget amp : ℕ → ℝ}
      {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i/s^3) w.W (budget n) (scale n) (amp n)},
      Growing r α par.A P₀ → ∀ q,
        LinearEnvelope T B (fun n => normalColumn (r n) R w.Ψ w.i q) ∧
        LinearEnvelope T B (fun n => normalColumn (r n) R w.Ψ w.o q) := by
  have ten := short.2.le
  have cap := (SheetRun.cap_le short.1 ten prep.bd.positive).trans prep.large
  obtain ⟨C₀,pc,run⟩ := uniform_realization w.a.p par short.1 prep.shared.start prep.settings.bp
    prep.shared.reach (chargeUnit ε) D (by linarith : (0:ℝ) ≤ R+11) prep.power
  have c : 0 ≤ currentCeiling (chargeUnit ε) C₀ L := by
    unfold currentCeiling
    positivity
  refine ⟨2*currentCeiling (chargeUnit ε) C₀ L,by positivity,?_⟩
  intro scale budget amp r ex q
  obtain ⟨a,b,c,d⟩ := PlanarResponse.tangential w q
  have i := incident a b (face_components (device_inner w) (prep.bd.core q))
    (face_components (device_inner w) (prep.bd.inside q))
  have o := incident c d (face_components (device_outer w) (prep.bd.outside q))
    (face_components (device_outer w) (prep.bd.vacuum q))
  have h := prep.shared.inner.fits (inventory x) (chargeUnit ε)
  have k := prep.shared.outer.fits (inventory y) (chargeUnit ε)
  have f := fits_vacuum (charges (chargeUnit ε)) prep.shared.start.le P₀
  obtain ⟨u,pu⟩ := run cap h k i
  obtain ⟨v,pv⟩ := run cap k f o
  obtain ⟨a₀,b₀⟩ := prefix_untouched u v prep.shared prep.settings.hc prep.settings.hq
    (by linarith) prep.settings.hl ten
  have length : 2*T+2 ≤ R+11 := by linarith
  have wide : T+1 ≤ R := by linarith
  obtain ⟨au,bv⟩ := prefix_normal (R := R+1) u v prep.shared prep.settings.hc prep.settings.hq
    (by linarith) (by linarith) prep.settings.hl ten
  have size (j : CurvedFace) (x : Space) (h : x ∈ closedBall (0:Space) (1+R)) :
      |⟪x,outward w.Ψ j q⟫| + T ≤ R+11 := by
    have z := abs_real_inner_le_norm x (outward w.Ψ j q)
    unfold outward at z
    rw [norm_neg,(device_inner w).reg.normal_unit,mul_one] at z
    unfold outward
    linarith [mem_closedBall_zero_iff.mp h]
  have i₀ : NormalLimit T R C₀ (fun n => normalColumn (r n) R w.Ψ w.i q) u :=
    ⟨pu.le,a₀,wide,au,normal_column_limit (device_inner w) au wide
      (ex.inner_normal_gap short length (isCompact_closedBall _ _) (size w.i) u)⟩
  have o₀ : NormalLimit T R C₀ (fun n => normalColumn (r n) R w.Ψ w.o q) v :=
    ⟨pv.le,b₀,wide,bv,normal_column_limit (device_outer w) bv wide
      (ex.outer_normal_gap short length (isCompact_closedBall _ _) (size w.o) v)⟩
  exact ⟨i₀.envelope (fun n => normalColumn_integrable (r n) (device_inner w) R T q),
    o₀.envelope (fun n => normalColumn_integrable (r n) (device_outer w) R T q)⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
