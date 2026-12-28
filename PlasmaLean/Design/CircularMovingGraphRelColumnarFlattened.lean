/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnarGrowing
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorRealize

/-! # The limiting column through a point on either measured face -/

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
open Conduction.Transit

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



theorem Growing.singular_rate (ex : Growing r α M P) : Sample.Singular L angle := by
  rw [ex.law]
  exact fun i => ⟨α i,Bath.AngleTest.inverse_cube _ (ex.power i)⟩

theorem Growing.flattened (ex : Growing r α M P) (short : T ∈ Ioo (0:ℝ) 10)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (side : j = w.i ∨ j = w.o) (q : AnglePoint) (S : ℝ) :
    ∃ G : ℝ × ℝ → ℝ, (∀ y, 0 ≤ G y) ∧ Measurable G ∧ (∃ C, ∀ t s, ‖G (t,s)‖ ≤ C) ∧
      ∀ J ⊆ closedBall (0:Space) S, IsCompact J →
        Tendsto (fun n => meteredAmount (r n) T J (scale n • movedPoint w.Ψ j q))
          atTop (𝓝 (Transit.column T J (outward w.Ψ j q) G)) := by
  let R := max S 11
  have radius : 11 ≤ R := le_max_right _ _
  obtain ⟨_,_,both⟩ := ex.normal_limits short radius bd large
  obtain ⟨u,v,_⟩ := both q
  have length : 2*T+2 ≤ R+11 := by linarith [short.2]
  have wide (j : CurvedFace) (x : Space) (h : x ∈ closedBall (0:Space) S) :
      |⟪x,outward w.Ψ j q⟫| + T ≤ R+11 := by
    have z := abs_real_inner_le_norm x (outward w.Ψ j q)
    unfold outward at z
    rw [norm_neg,(device_inner w).reg.normal_unit,mul_one] at z
    unfold outward
    linarith [mem_closedBall_zero_iff.mp h,show S ≤ R from le_max_left _ _,short.2]
  rcases side with rfl|rfl
  · exact ⟨Transit.profile u,profile_nonneg u,(profile_meas u).1,(profile_meas u).2,
      fun _ a c => ex.inner_column short length c (fun x h => wide _ x (a h)) u⟩
  exact ⟨Transit.profile v,profile_nonneg v,(profile_meas v).1,(profile_meas v).2,
    fun _ a c => ex.outer_column short length c (fun x h => wide _ x (a h)) v⟩
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
