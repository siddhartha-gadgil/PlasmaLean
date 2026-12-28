/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorSample

/-! # The normal current detected on fixed columns converges in time-integrated norm -/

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


section
variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
private theorem normal_tube_finite {G : ℝ → Space → ℝ} {g : ℝ → ℝ → ℝ} {K : ℝ}
    (m : Measurable (Function.uncurry G)) (h : ∀ t x, ‖G t x‖ ≤ C)
    (gm : Measurable (Function.uncurry g)) (b : ∀ t ∈ Icc 0 T, ∀ z, ‖g t z‖ ≤ K)
    (n : Space) (R : ℝ) : Integrable (fun y : ℝ × Space => |G y.1 y.2 - g y.1 ⟪y.2,n⟫|)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (closedBall 0 (1+R)))) := by
    have cm : Continuous (fun y : ℝ × Space => (y.1,⟪y.2,n⟫)) :=
      continuous_fst.prodMk (continuous_snd.inner continuous_const)
    let : IsFiniteMeasure (volume.restrict (closedBall (0:Space) (1+R))) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
    refine Integrable.of_bound (m.sub (gm.comp cm.measurable)).norm.aestronglyMeasurable
      (C+K) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with y hy
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (h _ _) (b _ (Ioc_subset_Icc_self hy) _))

private theorem normal_temporal_cost {G : ℝ → Space → ℝ} {g : ℝ → ℝ → ℝ}
    {K A : ℝ} {n : Space} {f w : ℝ → ℝ}
    (m : Measurable (Function.uncurry G)) (h : ∀ t x, ‖G t x‖ ≤ C)
    (gm : Measurable (Function.uncurry g)) (b : ∀ t ∈ Icc 0 T, ∀ z, ‖g t z‖ ≤ K)
    (unit : ‖n‖ = 1) (cap : ∀ x, weights x ≤ A)
    (fin : IntegrableOn f (Ioc 0 T)) (win : IntegrableOn w (Ioc 0 T))
    (eq : ∀ t, f t = scan R n (G t))
    (stable : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ y : ℝ, |y| ≤ 1 →
      (∫ r in Icc (-R) R, g t (r+y)) = w t) :
    (∫ t in Ioc 0 T, |f t - w t|) ≤ (A * volume.real (Icc (-R) R)) *
      ∫ t in Ioc 0 T, ∫ x in closedBall (0:Space) (1+R), |G t x - g t ⟪x,n⟫| := by
  have i := normal_tube_finite m h gm b n R
  rw [← integral_const_mul]
  refine integral_mono_ae (fin.sub win).abs (i.integral_prod_left.const_mul _) ?_
  filter_upwards [stable,ae_restrict_mem measurableSet_Ioc] with t stab ht
  have gc : Measurable (g t) := gm.comp (show Measurable (fun z : ℝ => (t,z)) by fun_prop)
  have gb := b t (Ioc_subset_Icc_self ht)
  have sc := scan_line gc gb unit stab
  have z : Continuous (fun x => ⟪x,n⟫) := continuous_id.inner continuous_const
  have gt : Measurable (G t) := m.comp (show Measurable (fun x : Space => (t,x)) by fun_prop)
  have gn : Measurable (fun x => g t ⟪x,n⟫) := gc.comp z.measurable
  simp only [eq,← sc]
  exact scan_cost (R := R) gt (h t) gn (fun _ => gb _) unit cap

theorem normalColumn_error (a : PhysicalFace Ψ j) (q : AnglePoint)
    (u : Realization T e M P D Z L d par angle H l r₀)
    (supported : NormalFan u (R+1)) (wide : T+1 ≤ R)
    {A : ℝ} (cap : ∀ x, weights x ≤ A) :
    (∫ t in Ioc 0 T, |normalColumn r R Ψ j q t - normalSignal e L (linePhase u.b u.g) t|) ≤
      (A * volume.real (Icc (-R) R)) *
        meteredGap r T (closedBall 0 (1+R)) (Λ • movedPoint Ψ j q)
          (outward Ψ j q) (outward Ψ j q) (normalSlot u) := by
  let p := Λ • movedPoint Ψ j q
  let n := outward Ψ j q
  let v := outward Ψ j q
  let G (t : ℝ) (x : Space) := ⟪density r t (x+p),v⟫
  let g (t z : ℝ) := normalCurrent u (t,z) 2
  have unit : ‖n‖ = 1 := by unfold n outward; rw [norm_neg,a.reg.normal_unit]
  have c : Continuous (fun y : ℝ × Space => (y.1,y.2+p)) := by fun_prop
  have m : Measurable (Function.uncurry G) :=
    (show Continuous (fun x => ⟪x,v⟫) by fun_prop).measurable.comp ((density_meas r).comp c.measurable)
  have h (t x) : ‖G t x‖ ≤ densityCap ε par N L * ‖v‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (density_le r _ _) (norm_nonneg _))
  have reg := Plane.regular_current u T
  obtain ⟨K,b⟩ := reg.bound
  have gm : Measurable (Function.uncurry g) :=
    (PiLp.continuous_apply 2 _ 2).measurable.comp reg.meas
  simp only [meteredGap,normalSlot_eq]
  exact normal_temporal_cost m h gm (fun t ht z => (PiLp.norm_apply_le _ _).trans (b _ ht z))
    unit cap (normalColumn_integrable r a R T q) (normal_signal_integrable u)
    (fun t => columnTest_scan (density_at r t) (density_le r t) _ _ _ _)
    (supported.shift wide)

end
variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}

theorem normal_column_limit (a : PhysicalFace Ψ j)
    {u : Realization T e M P D Z L d par angle H l r₀}
    (supported : NormalFan u (R+1)) (wide : T+1 ≤ R)
    (lim : Tendsto (fun n => meteredGap (r n) T (closedBall 0 (1+R))
      (scale n • movedPoint Ψ j q) (outward Ψ j q) (outward Ψ j q)
      (normalSlot u)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Ioc 0 T, |normalColumn (r n) R Ψ j q t -
      normalSignal e L (linePhase u.b u.g) t|) atTop (𝓝 0) := by
  obtain ⟨A,_,cap⟩ := weights_bound
  have z := lim.const_mul (A * volume.real (Icc (-R) R))
  rw [mul_zero] at z
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => normalColumn_error (r n) a q u supported wide cap) z


end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
