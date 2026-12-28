/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMeterBounds

/-! # The same physical probe on a metered run and its approximations -/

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


/-- The reading on the metered nonlinear solution, in the same field
and length normalization as the kinetic equations. -/
def meterProbe (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (T : ℝ) (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : AnglePoint) (t : ℝ) :=
  ∫ x in closedBall (0:Space) (1+T), disk Ψ j q t x *
    ⟪density r t (x + Λ • movedPoint Ψ j q),secondAxis Ψ j q⟫

variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)

theorem meterProbe_meas (a : PhysicalFace Ψ j) (T : ℝ) :
    Measurable (Function.uncurry (meterProbe r T Ψ j)) := by
  let U (q : AnglePoint) := Λ • movedPoint Ψ j q
  let F (y : AnglePoint × ℝ) (x : Space) := disk Ψ j y.1 y.2 x *
    ⟪density r y.2 (x + U y.1),secondAxis Ψ j y.1⟫
  have c : Continuous U := (continuous_const (y := Λ)).smul a.point
  have me : Measurable (Function.uncurry F) := by
    have q : Measurable (fun y : (AnglePoint × ℝ) × Space => y.1.1) :=
      measurable_fst.comp measurable_fst
    have c₁ : Measurable (fun y : (AnglePoint × ℝ) × Space => density r y.1.2 (y.2 + U y.1.1)) :=
      (density_meas r).comp (show Measurable (fun y : (AnglePoint × ℝ) × Space =>
        (y.1.2,y.2 + U y.1.1)) from (by fun_prop : Continuous
          (fun y : (AnglePoint × ℝ) × Space => (y.1.2,y.2 + U y.1.1))).measurable)
    have c₂ : Continuous (fun y : Space × Space => ⟪y.1,y.2⟫) :=
      continuous_fst.inner continuous_snd
    exact a.disk_meas.mul (c₂.measurable.comp (c₁.prodMk (a.second.measurable.comp q)))
  exact me.stronglyMeasurable.integral_prod_right.measurable

theorem PhysicalFace.unit (a : PhysicalFace Ψ j) (q : AnglePoint) :
    ‖secondAxis Ψ j q‖ = 1 := by
  obtain ⟨_,_,emb,m⟩ := a.shape
  exact (frame a.reg j emb m q).2.1

theorem densityCap_nonneg (ε : ℝ) (par : Parameters) (N L : ℝ) :
    0 ≤ densityCap ε par N L := by unfold densityCap; positivity

def readingCap (ε : ℝ) (par : Parameters) (N L T H : ℝ) :=
  volume.real (closedBall (0:Space) (1+T)) * (H * densityCap ε par N L)

theorem reading_bound {H : ℝ} (a : PhysicalFace Ψ j) (q : AnglePoint) {t : ℝ}
    {F : Space → Space} (bd : ∀ x, ‖disk Ψ j q t x‖ ≤ H)
    (cap : ∀ᵐ x, ‖F x‖ ≤ densityCap ε par N L) :
    ‖∫ x in closedBall (0:Space) (1+T), disk Ψ j q t x * ⟪F x,secondAxis Ψ j q⟫‖ ≤
      readingCap ε par N L T H := by
  have i : IntegrableOn (fun _ : Space => H * densityCap ε par N L)
      (closedBall 0 (1+T)) := integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  refine (norm_integral_le_of_norm_le i.integrable ?_).trans_eq ?_
  · filter_upwards [ae_restrict_of_ae cap] with x h
    have p := abs_real_inner_le_norm (F x) (secondAxis Ψ j q)
    rw [a.unit q,mul_one] at p
    rw [norm_mul,Real.norm_eq_abs ⟪_,_⟫]
    exact mul_le_mul (bd x) (p.trans h) (abs_nonneg _) ((norm_nonneg _).trans (bd x))
  rw [setIntegral_const,smul_eq_mul]
  rfl

theorem meterProbe_le (a : PhysicalFace Ψ j) {H : ℝ}
    (bd : ∀ t x, ‖disk Ψ j q t x‖ ≤ H) (t : ℝ) :
    ‖meterProbe r T Ψ j q t‖ ≤ readingCap ε par N L T H :=
  reading_bound a q (bd t) (.of_forall fun _ => density_le r t _)

theorem meterProbe_integrable (a : PhysicalFace Ψ j) (T : ℝ) (q : AnglePoint) :
    IntegrableOn (meterProbe r T Ψ j q) (Ioc 0 T) := by
  obtain ⟨H,_,bd⟩ := disk_bounded
  have m := (meterProbe_meas r a T).comp
    (show Measurable (fun t : ℝ => (q,t)) by fun_prop)
  exact Integrable.of_bound m.aestronglyMeasurable (readingCap ε par N L T H)
    (.of_forall fun t => meterProbe_le r a (T := T) (bd Ψ j q) t)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
