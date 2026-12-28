/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMeterProbe

/-! # Convergence on a fixed device before the dilation limit -/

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


theorem kinetic_meas {f : Total}
    (off : ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f z = 0) (e : ℝ) :
    AEStronglyMeasurable (kineticCurrent e L f) volume :=
  (readE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable
    (Species.current masses (charges e) masses_pos f))).congr ((kinetic_eq off e).mono fun _ h => h.symm)

variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)

def approxProbe (T : ℝ) (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : AnglePoint) (k : ℕ) :=
  probeCurrent T (chargeUnit ε) L Λ (r.run.run k).f Ψ j q

theorem approxProbe_limit (a : PhysicalFace Ψ j) (q : AnglePoint) (T : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      Tendsto (fun n => approxProbe r T Ψ j q (r.run.z n) t) atTop
        (𝓝 (meterProbe r T Ψ j q t)) := by
  let y := Λ • movedPoint Ψ j q
  have p := (measurePreserving_add_right volume y).quasiMeasurePreserving
  obtain ⟨H,_,bd⟩ := disk_bounded
  have i : IntegrableOn (fun _ : Space => H * densityCap ε par N L)
      (closedBall 0 (1+T)) := integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  have full := r.run.sample.mono.tendsto_atTop.eventually r.run.full
  filter_upwards [meter_limit r,ae_restrict_mem measurableSet_Ioc] with t lim ht
  let K (n : ℕ) (x : Space) := kineticCurrent (chargeUnit ε) L
    ((r.run.run (r.run.z n)).f t) (x+y)
  let F (n : ℕ) (x : Space) := disk Ψ j q t x * ⟪K n x,secondAxis Ψ j q⟫
  let G (x : Space) := disk Ψ j q t x * ⟪density r t (x+y),secondAxis Ψ j q⟫
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := G)
    (fun _ => H * densityCap ε par N L) ?_ ?_ i.integrable ?_
  · filter_upwards [full] with n hn
    have h : t ∈ Icc 0 (r.run.run (r.run.z n)).time := by rw [hn]; exact Ioc_subset_Icc_self ht
    have k : AEStronglyMeasurable (K n) volume :=
      (kinetic_meas (r.run.sample.cap _ _ h) _).comp_quasiMeasurePreserving p
    have m := (a.at_meas q).comp (show Measurable (fun x : Space => (t,x)) by fun_prop)
    exact m.aestronglyMeasurable.mul (k.restrict.inner aestronglyMeasurable_const)
  · filter_upwards [full] with n hn
    have h : t ∈ Icc 0 (r.run.run (r.run.z n)).time := by rw [hn]; exact Ioc_subset_Icc_self ht
    filter_upwards [ae_restrict_of_ae (p.ae (regularized_le r _ h))] with x hx
    have l := abs_real_inner_le_norm (K n x) (secondAxis Ψ j q)
    rw [a.unit q,mul_one] at l
    unfold F
    rw [norm_mul,Real.norm_eq_abs ⟪_,_⟫]
    exact mul_le_mul (bd Ψ j q t x) (l.trans hx) (abs_nonneg _)
      ((norm_nonneg _).trans (bd Ψ j q t x))
  · filter_upwards [ae_restrict_of_ae (p.ae lim)] with x hx
    exact (hx.inner tendsto_const_nhds).const_mul _

theorem approxProbe_cost (a : PhysicalFace Ψ j) (q : AnglePoint) (ten : T ≤ 10) :
    Tendsto (fun n => ∫ t in Ioc 0 T, |approxProbe r T Ψ j q (r.run.z n) t -
      meterProbe r T Ψ j q t|) atTop (𝓝 0) := by
  obtain ⟨H,_,bd⟩ := disk_bounded
  have full := r.run.sample.mono.tendsto_atTop.eventually r.run.full
  let A := readingCap ε par N L T H
  let F (n : ℕ) (t : ℝ) :=
    |approxProbe r T Ψ j q (r.run.z n) t - meterProbe r T Ψ j q t|
  have i : IntegrableOn (fun _ : ℝ => A + A) (Ioc 0 T) :=
    integrable_const _
  have k : (∫ _ : ℝ in Ioc 0 T, (0:ℝ)) = 0 := integral_zero _ _
  conv_rhs => rw [← k]
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun _ => (0:ℝ))
    (fun _ => A + A) ?_ ?_ i.integrable ?_
  · filter_upwards [full] with n hn
    have p := presented r.run.sample (n := r.run.z n) (ten.trans_eq hn.symm) (chargeUnit ε)
    exact ((probe_integrable p a Λ q).sub (meterProbe_integrable r a T q)).abs.aestronglyMeasurable
  · filter_upwards [full] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h : t ∈ Icc 0 (r.run.run (r.run.z n)).time := by
      rw [hn]
      exact ⟨ht.1.le,ht.2.trans ten⟩
    have p := (measurePreserving_add_right volume
      (Λ • movedPoint Ψ j q)).quasiMeasurePreserving
    have l : ‖approxProbe r T Ψ j q (r.run.z n) t‖ ≤ A :=
      reading_bound a q (bd _ _ _ _ ) (p.ae (regularized_le r _ h))
    unfold F
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add l (meterProbe_le r a (bd _ _ _) t))
  · filter_upwards [ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ten))
      (approxProbe_limit r a q T)] with t h
    simpa only [sub_self,abs_zero] using (h.sub (tendsto_const_nhds (x := meterProbe r T Ψ j q t))).abs

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
