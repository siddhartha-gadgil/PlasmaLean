/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarScan

/-! # Time-integrated comparison with a fixed normal segment -/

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



def meterColumn (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (R : ℝ) (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : AnglePoint) (t : ℝ) :=
  columnTest R (density r t) (Λ • movedPoint Ψ j q)
    (secondAxis Ψ j q) (outward Ψ j q)

variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)

theorem meterColumn_meas (a : PhysicalFace Ψ j) (R : ℝ) :
    Measurable (Function.uncurry (meterColumn r R Ψ j)) := by
  have k := blur_meas (density_meas r)
  let z (y : (AnglePoint × ℝ) × ℝ) :=
    Λ • movedPoint Ψ j y.1.1 + y.2 • outward Ψ j y.1.1
  have c : Continuous z :=
    ((continuous_const (y := Λ)).smul (a.point.comp (continuous_fst.comp continuous_fst))).add
      (continuous_snd.smul (a.normal.comp (continuous_fst.comp continuous_fst)))
  have u : Measurable (fun y : (AnglePoint × ℝ) × ℝ =>
      ⟪blur (density r y.1.2) (z y),secondAxis Ψ j y.1.1⟫) := by
    have b : Continuous (fun y : Space × Space => ⟪y.1,y.2⟫) := continuous_fst.inner continuous_snd
    exact b.measurable.comp ((k.comp
      ((measurable_snd.comp measurable_fst).prodMk c.measurable)).prodMk
        (a.second.measurable.comp (measurable_fst.comp measurable_fst)))
  let g (y : AnglePoint × ℝ) (i : ℝ) :=
    ⟪blur (density r y.2) (z (y,i)),secondAxis Ψ j y.1⟫
  have m : Measurable (Function.uncurry g) := u
  exact m.stronglyMeasurable.integral_prod_right.measurable

theorem meterColumn_bound (a : PhysicalFace Ψ j) (R : ℝ) (q : AnglePoint) (t : ℝ) :
    ‖meterColumn r R Ψ j q t‖ ≤ densityCap ε par N L * volume.real (Icc (-R) R) := by
  apply (columnTest_bound (density_le r t) R _ _ _).trans
  rw [a.unit,mul_one]

theorem meterColumn_integrable (a : PhysicalFace Ψ j) (R T : ℝ) (q : AnglePoint) :
    IntegrableOn (meterColumn r R Ψ j q) (Ioc 0 T) := by
  have m := (meterColumn_meas r a R).comp
    (show Measurable (fun t : ℝ => (q,t)) by fun_prop)
  exact Integrable.of_bound m.aestronglyMeasurable _ (.of_forall (meterColumn_bound r a R q))

theorem density_at (t : ℝ) : Measurable (density r t) :=
  (density_meas r).comp (show Measurable (fun x : Space => (t,x)) by fun_prop)

private theorem tube_finite {G : ℝ → Space → ℝ} {g : ℝ → ℝ → ℝ} {K : ℝ}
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

private theorem temporal_cost {G : ℝ → Space → ℝ} {g : ℝ → ℝ → ℝ}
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
  have i := tube_finite m h gm b n R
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

theorem meterColumn_error (a : PhysicalFace Ψ j) (q : AnglePoint)
    (u : Realization T e M P D Z L d par angle H l r₀)
    (supported : FanSupported u (R+1)) (wide : T+1 ≤ R)
    {A : ℝ} (cap : ∀ x, weights x ≤ A) :
    (∫ t in Ioc 0 T, |meterColumn r R Ψ j q t - signal e L (linePhase u.b u.g) t|) ≤
      (A * volume.real (Icc (-R) R)) *
        meteredGap r T (closedBall 0 (1+R)) (Λ • movedPoint Ψ j q)
          (secondAxis Ψ j q) (outward Ψ j q) (normalCurrent u) := by
  let p := Λ • movedPoint Ψ j q
  let n := outward Ψ j q
  let v := secondAxis Ψ j q
  let G (t : ℝ) (x : Space) := ⟪density r t (x+p),v⟫
  let g (t z : ℝ) := normalCurrent u (t,z) 1
  have unit : ‖n‖ = 1 := by unfold n outward; rw [norm_neg,a.reg.normal_unit]
  have c : Continuous (fun y : ℝ × Space => (y.1,y.2+p)) := by fun_prop
  have m : Measurable (Function.uncurry G) :=
    (show Continuous (fun x => ⟪x,v⟫) by fun_prop).measurable.comp ((density_meas r).comp c.measurable)
  have h (t x) : ‖G t x‖ ≤ densityCap ε par N L * ‖v‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (density_le r _ _) (norm_nonneg _))
  have reg := Plane.regular_current u T
  obtain ⟨K,b⟩ := reg.bound
  have gm : Measurable (Function.uncurry g) :=
    (PiLp.continuous_apply 2 _ 1).measurable.comp reg.meas
  exact temporal_cost m h gm (fun t ht z => (PiLp.norm_apply_le _ _).trans (b _ ht z))
    unit cap (meterColumn_integrable r a R T q) (signal_integrable u a q)
    (fun t => columnTest_scan (density_at r t) (density_le r t) _ _ _ _)
    (supported.shift wide)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
