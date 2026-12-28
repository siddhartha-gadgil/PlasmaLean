/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionTube

/-! # A common fixed band for all amplitudes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open scoped NNReal

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {κ : ℝ≥0} {h ρ d : ℝ}

theorem Shape.axis_floor (sh : Shape κ ρ v H) :
    ∀ z ∈ closure (core v.S v.w), ρ < √(Design.RationalStellarator.r2 z) := by
  intro z hz
  let rho := fun z : Space => z 0 ^ 2 + z 1 ^ 2
  have cr : Continuous rho := by unfold rho; fun_prop
  obtain ⟨y,hy,min⟩ := v.dom.co.exists_isMinOn
    ⟨_,hz⟩ cr.continuousOn
  have py : 0 < rho y := body_axial v hy
  have bd : y ∈ frontier (core v.S v.w) := by
    refine ⟨hy,?_⟩
    intro hi
    have cy : Continuous (fun t : ℝ => t • y) := by fun_prop
    have n : ∀ᶠ t in 𝓝[<] (1:ℝ), t • y ∈ core v.S v.w := by
      apply (cy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      exact v.dom.oo.mem_nhds (by simpa using interior_subset hi)
    obtain ⟨t,ht,pt,lt⟩ := (n.and ((eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (a := (1:ℝ)) (s := Iio _)))).exists
    have e : rho (t • y) = t^2 * rho y := by simp [rho,mul_pow,mul_add]
    have t2 : t^2 < 1 := by nlinarith [show t < 1 from lt]
    exact (lt_of_eq_of_lt e (mul_lt_of_lt_one_left py t2)).not_ge (min (subset_closure ht))
  have out := component_frontier v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed _ bd
  exact (sh.2.2.2.1 y out).trans_le (Real.sqrt_le_sqrt (min hz))

theorem Shape.meridian (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (sh : Shape κ ρ v H) (p : 0 < h) (le : h ≤ ρ) :
    ∀ᶠ Λ : ℝ in atTop, Ready v W h Λ := by
  let rho := fun z : Space => z 0 ^ 2 + z 1 ^ 2
  have cr : Continuous rho := by unfold rho; fun_prop
  let Ω := W ∩ {z | h^2 < rho z}
  have op : IsOpen Ω := w.wall.op.inter (isOpen_lt continuous_const cr)
  have sub : closure (core v.S v.w) ⊆ Ω :=
    fun _ hz => ⟨w.gap hz,(Real.lt_sqrt p.le).mp (le.trans_lt (sh.axis_floor _ hz))⟩
  obtain ⟨δ,pδ,ext⟩ := reference_exists op (W:=W) inter_subset_left sub
  filter_upwards [eventually_gt_atTop 0,carrier_eventually v pδ] with Λ pl c
  refine ⟨pl,?_⟩
  intro f hf
  obtain ⟨A,a⟩ := ext (cut f)
    (fun _ hz => (hf.closed p hz.2).1.contDiffWithinAt) (fun _ hz => (hf.closed p hz.2).2)
  exact ⟨A,a.supp,a.ready pl c⟩

theorem Shape.inner_ball (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (sh : Shape κ ρ v H) (p : 0 < ρ) :
    closedBall (Axis.circle 0) (ρ/2) ⊆ core v.R v.z := by
  have off : Axis.circle 0 ∉ cthickening (ρ/2) (frontier (core v.R v.z)) := by
    intro g
    obtain ⟨y,hy,dy⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' p (half_lt_self p) _ g)
    have m := component_frontier v.dom.inner.periodicTorus.isCompact_range_torusMap.isClosed _ hy
    exact (sh.2.2.1 y m).not_ge (by rw [dist_comm]; exact dy.le)
  intro y hy
  exact (Cuts.side off (by rw [dist_comm]; exact mem_closedBall.mp hy)).mpr w.pressure.2.1

private theorem scale_disk (pd : 0 < d) {η : ℝ} (a : η ∈ band h d)
    {q : Cone.Tangent} (b : q ∈ disk h d) :
    (d⁻¹ • q,d⁻¹*η) ∈ ball (centre,0) h := by
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨?_,?_⟩
  · change dist (d⁻¹ • q) centre < h
    have z := mem_ball.mp b
    have l := mul_lt_mul_of_pos_left z (inv_pos.mpr pd)
    rw [inv_mul_cancel_left₀ pd.ne',← Real.norm_of_nonneg (inv_nonneg.mpr pd.le),
      ← dist_smul₀,inv_smul_smul₀ pd.ne'] at l
    exact l
  change dist (d⁻¹*η) 0 < h
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (inv_pos.mpr pd),inv_mul_lt_iff₀ pd]
  exact abs_lt.mpr a

/-- Every device uses the same reference half-width and area, independently
of amplitude and of the conditioning of the field-line coordinates. -/
theorem uniform_band (pρ : 0 < ρ) :
    ∃ h : ℝ, 0 < h ∧ ∀ {K : Set Space} {l : ℝ} {j : Jet K 0}
      {A B D E : AnglePoint → Space} {v : TraceVacuum l j A B D E} {H : Space → Space}
      {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V J W : Set Space} {μ p₁ p₂ β C₁ : ℝ}
      {κ : ℝ≥0}, WallData v H μ p₁ p₂ β i o U V J W Ψ C₁ → Shape κ ρ v H →
      ∀ᶠ Λ : ℝ in atTop, Ready v W h Λ ∧ CollarBound v (twoFaceCost κ) Λ ∧
        DiskBand v h (SI.light*Λ) := by
  let S := ball (Axis.circle 0) (ρ/2)
  have n : S ∩ {z : Space | 0 < z 0} ∈ 𝓝 (slice (centre,0)) := by
    rw [slice_centre]
    exact inter_mem (ball_mem_nhds _ (half_pos pρ)) ((isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (by simp [Axis.circle,coordVec]))
  obtain ⟨h,ph,chart⟩ := Metric.mem_nhds_iff.mp (slice_cont.continuousAt n)
  refine ⟨min h ρ,lt_min ph pρ,?_⟩
  intro K l j A B D E v H i o Ψ U V J W μ p₁ p₂ β C₁ κ w sh
  have sub := sh.inner_ball w pρ
  obtain ⟨_,_,c⟩ := common_collar v (regular_ball _ (half_pos pρ).le)
    (closure_ball_subset_closedBall.trans sub)
  filter_upwards [sh.meridian w (lt_min ph pρ) (min_le_right _ _),c,eventually_ge_atTop 26]
    with Λ ready a le
  obtain ⟨bad,t⟩ := a
  refine ⟨ready,sh.collar le,?_⟩
  intro η hy q hq
  have pd := mul_pos light_pos ready.1
  have b : Dilation.back (SI.light*Λ) (slice (q,η)) ∈ S ∩ {z : Space | 0 < z 0} := by
    rw [slice_scaled]
    exact chart (ball_subset_ball (min_le_left _ _) (scale_disk pd hy hq))
  exact ⟨(mul_pos_iff_of_pos_left (inv_pos.mpr pd)).mp b.2,
    sub (ball_subset_closedBall b.1),fun g =>
      Set.disjoint_left.mp t.separated (collar_subset t le_rfl g) b.1⟩


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
