/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWeakCurrent

/-! # Uniform approximation of a full volume reading over the pulse -/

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


variable {A : Space → Space}

theorem volume_test_integrable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (pl : 0 < Λ) (c : Continuous A) (k : HasCompactSupport A) (T : ℝ) :
    IntegrableOn (fun t => volumeTest Λ (density r t) A) (Ioc 0 T) := by
  let f (t : ℝ) (x : Space) := ⟪density r t x,A (Dilation.back Λ x)⟫
  have c₀ : Continuous (fun x => A (Dilation.back Λ x)) :=
    c.comp (show Continuous (Dilation.back Λ) by unfold Dilation.back; fun_prop)
  have h : Continuous (fun y : Space × Space => ⟪y.1,y.2⟫) := continuous_fst.inner continuous_snd
  have m : Measurable (Function.uncurry f) :=
    h.measurable.comp ((density_meas r).prodMk (c₀.measurable.comp measurable_snd))
  have i : Integrable (fun x => A (Dilation.back Λ x)) :=
    (c.integrable_of_hasCompactSupport k).comp_smul (inv_ne_zero pl.ne')
  have z : Measurable (fun t => ∫ x, f t x) := m.stronglyMeasurable.integral_prod_right.measurable
  have a : IntegrableOn (fun t => ∫ x, f t x) (Ioc 0 T) := by
    refine Integrable.of_bound z.aestronglyMeasurable
      (∫ x, densityCap ε par N L * ‖A (Dilation.back Λ x)‖) (.of_forall fun t => ?_)
    refine norm_integral_le_of_norm_le (i.norm.const_mul _) (.of_forall fun x => ?_)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (density_le r t x) (norm_nonneg _))
  exact a.const_mul (Λ^2)⁻¹

private theorem compare_four {a b c d f g U V δ : ℝ} (h : |b-a| < δ/2)
    (eq : b = c+d) (i : |c-f| ≤ U) (o : |d-g| ≤ V) (p : U+V < δ/2) :
    |a-(f+g)| < δ := by
  have l := (abs_add_le (c-f) (d-g)).trans (add_le_add i o)
  rw [show c-f+(d-g) = b-(f+g) by rw [eq]; ring] at l
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ b _).trans_lt (by linarith)

theorem Growing.volume_approx (ex : Growing r α M P)
    (c : Continuous A) (k : HasCompactSupport A)
    (i : Tracks w.Ψ w.i A) (o : Tracks w.Ψ w.o A) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 10,
      |volumeTest (scale n) (density (r n) t) A - torusColumns (r n) 14 t| < δ := by
  let K := densityCap ε par N L
  have h := (((device_inner w).error_limit c 14).const_mul K).add
    (((device_outer w).error_limit c 14).const_mul K)
  rw [mul_zero,zero_add] at h
  have pos : 0 ≤ (14:ℝ) := by norm_num
  have dh : 0 < δ/2 := half_pos hd
  have v := blur_near w c k (densityCap_nonneg ε par N L) dh
  filter_upwards [ex.growing.eventually v,ex.growing.eventually (bands_disjoint w 14),
    ex.growing.eventually (h.eventually_lt_const dh),
    ex.growing.eventually ((device_inner w).band_compare (C:=K) c pos),
    ex.growing.eventually ((device_outer w).band_compare (C:=K) c pos)] with n a sep b l u t ht
  rw [torus_integral (r n) c i o]
  have m := density_at (r n) t
  have f := density_le (r n) t
  have j := blur_density (r n) t
  exact compare_four (a _ m f (density_off (r n) ht))
    (volumeTest_blur (r n) (c.integrable_of_hasCompactSupport k) (ex.positive n) sep ht)
    (l _ j (blur_bound f)) (u _ j (blur_bound f)) b

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
