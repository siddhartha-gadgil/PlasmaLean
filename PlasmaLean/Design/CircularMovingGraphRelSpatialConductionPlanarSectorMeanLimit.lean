/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorMean

/-! # The nonlinear normal response vanishes to quadratic order under zero-mean weights -/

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


variable {A : Space → Space} {B : AnglePoint → ℝ} {K : ℝ}
local instance : IsFiniteMeasure angles := by unfold angles; infer_instance

theorem no_normal_coefficient (f : PhysicalFace Ψ j) (c : Continuous A) (b : Continuous B)
    (trace : ∀ q, tubeField Ψ j A (0,q) = B q • outward Ψ j q)
    (zero : (∫ q, B q ∂angles.prod angles) = 0) (time : 0 < T) (pk : 0 ≤ K)
    (read : ∀ q, ∃ g, Reading T K 0 (fun n => normalDifference (r n) R Ψ j q) g) :
    ∃ C : ℝ, ∃ g, Reading T C 0
      (fun n t => faceTest Ψ j R (scale n) (blur (density (r n) t)) A) g := by
  choose g h using read
  let F (n : ℕ) (q : AnglePoint) (t : ℝ) := B q * normalDifference (r n) R Ψ j q t
  have w (q : AnglePoint) :
      Reading T (|B q| * K) 0 (fun n => F n q) (fun t => B q * g q t) := by
    have l := (h q).scale (g := fun n => F n q) (A:=B q) (fun _ _ _ => rfl)
    rwa [mul_zero] at l
  obtain ⟨U,pu,d⟩ := angular_bound b
  have meas (n) : Measurable (Function.uncurry (F n)) := by
    have v := normalColumn_meas (r n) f R
    have u := v.comp (show Measurable (fun q : AnglePoint × ℝ => ((0:AnglePoint),q.2))
      by fun_prop)
    exact (b.measurable.comp measurable_fst).mul (v.sub u)
  let J := densityCap ε par N L * volume.real (Icc (-R) R)
  have bd (n) (q : AnglePoint) (hq : q ∈ angularBox) (t) : |F n q t| ≤ U*(J+J) := by
    unfold F
    rw [normalDifference,abs_mul]
    refine mul_le_mul (d _ hq) ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) pu
    · exact normalColumn_bound (r n) f R q t
    exact normalColumn_bound (r n) f R 0 t
  have upper (q : AnglePoint) (hq : q ∈ angularBox) : |B q| * K ≤ U*K :=
    mul_le_mul_of_nonneg_right (d q hq) pk
  obtain ⟨G,u⟩ := full_angular_reading (A:=fun q => |B q| * K) (B:=fun _ => 0)
    (F:=F) (g:=fun q t => B q * g q t) time (mul_nonneg pu pk) w meas bd upper
  simp only [integral_zero] at u
  simp_rw [normal_residual_eq _ f c b trace zero]
  exact ⟨_,G,u⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
