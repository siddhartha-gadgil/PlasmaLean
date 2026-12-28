/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionSchedule

/-! # A protected core disk in every section of the same meridional band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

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


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {h d M : ℝ}

/-- Centre in the radial and vertical coordinates. -/
def centre : Cone.Tangent := EuclideanSpace.single 0 1

theorem slice_centre : slice (centre,0) = Axis.circle 0 := by
  ext i
  fin_cases i <;> simp [slice_zero,slice_one,slice_two,centre,Axis.circle,coordVec]

theorem slice_cont : Continuous slice := by
  have a : ContDiff ℝ 1 slice := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i <;> simp [slice_zero,slice_one,slice_two] <;> fun_prop
  exact a.continuous

theorem slice_scaled (d : ℝ) (q : Cone.Tangent) (η : ℝ) :
    Dilation.back d (slice (q,η)) = slice (d⁻¹ • q,d⁻¹*η) := by
  ext i
  fin_cases i <;> simp [Dilation.back,slice_zero,slice_one,slice_two]

def disk (h d : ℝ) := ball (d • centre) (d*h)

theorem disk_area (ph : 0 < h) (pd : 0 < d) :
    volume.real (disk h d) = π * (d*h)^2 := by
  rw [disk,Measure.real,EuclideanSpace.volume_ball (Fin 2)]
  norm_num [Real.sq_sqrt Real.pi_pos.le,Real.Gamma_add_one,ENNReal.toReal_ofReal
    (mul_pos pd ph).le, Real.pi_pos.le]
  ring

/-- Each half-plane crosses a disk of radius `d*h` in the inner core.
The disk avoids both release collars by the full pulse margin. -/
def DiskBand (v : TraceVacuum l j A₀ B₀ D₀ E₀) (h d : ℝ) : Prop :=
  ∀ η ∈ band h d, ∀ q ∈ disk h d,
    0 < slice (q,η) 0 ∧ Dilation.back d (slice (q,η)) ∈ core v.R v.z ∧
    slice (q,η) ∉ MeteredRun.collar v d (SI.light*23)

private theorem scaled_chart (pd : 0 < d) {η : ℝ} (a : η ∈ band h d)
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

theorem disk_band (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁) :
    ∃ h M : ℝ, 0 < h ∧ 0 < M ∧ ∀ᶠ Λ in atTop,
      Ready v W h Λ ∧ CollarBound v M Λ ∧ DiskBand v h (SI.light*Λ) := by
  obtain ⟨h₀,p₀,c₀⟩ := meridian w
  obtain ⟨b,pb,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (v.dom.oi.mem_nhds w.pressure.2.1)
  let S := ball (Axis.circle 0) b
  obtain ⟨M,pM,c⟩ := common_collar v (regular_ball _ pb.le)
    (closure_ball_subset_closedBall.trans sub)
  have n : S ∩ {z : Space | 0 < z 0} ∈ 𝓝 (slice (centre,0)) := by
    rw [slice_centre]
    exact inter_mem (ball_mem_nhds _ pb) ((isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (by simp [Axis.circle,coordVec]))
  obtain ⟨h,ph,chart⟩ := Metric.mem_nhds_iff.mp (slice_cont.continuousAt n)
  refine ⟨min h h₀,M,lt_min ph p₀,pM,?_⟩
  filter_upwards [c₀,c] with Λ ready a
  obtain ⟨bad,t⟩ := a
  refine ⟨⟨ready.1,fun f p => ready.2 f ⟨p.regular,fun s hs =>
    p.support s ((min_le_right _ _).trans hs)⟩⟩,
    (measureReal_mono (collar_subset t (by norm_num : (13:ℝ) ≤ 23)) t.finite).trans t.size,?_⟩
  intro η hy q hq
  have pd := mul_pos light_pos ready.1
  have b : Dilation.back (SI.light*Λ) (slice (q,η)) ∈ S ∩ {z : Space | 0 < z 0} := by
    rw [slice_scaled]
    exact chart (ball_subset_ball (min_le_left _ _) (scaled_chart pd hy hq))
  exact ⟨(mul_pos_iff_of_pos_left (inv_pos.mpr pd)).mp b.2,
    sub (ball_subset_closedBall b.1),fun g =>
      Set.disjoint_left.mp t.separated (collar_subset t le_rfl g) b.1⟩

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
variable {T : Set ℝ}

/-- Inside the common disk, the actual conduction density is zero and the
measured electromagnetic field stays at launch values, a.e. in disk area
at every scheduled time. -/
def FrozenDisk (h : ℝ) (T : Set ℝ) (η : ℝ) : Prop :=
  ∀ t ∈ T, ∀ᵐ q ∂volume.restrict (disk h (SI.light*Λ)),
    densitySI r t (slice (q,η)) = 0 ∧ r.system.E t (slice (q,η)) = 0 ∧
    r.system.B t (slice (q,η)) = magneticUnit ε •
      v.field H (Dilation.back (SI.light*Λ) (slice (q,η)))

theorem frozen_disks (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (pl : 0 < Λ) (db : DiskBand v h (SI.light*Λ))
    (ct : T.Countable) (sub : T ⊆ Icc (0:ℝ) 10) :
    ∀ᵐ η ∂volume.restrict (band h (SI.light*Λ)), FrozenDisk r h T η := by
  unfold FrozenDisk
  apply (ae_ball_iff ct).mpr
  intro t ht
  have a := (off r he (sub ht)).and (r.fields_off_collar w pl (sub ht))
  have b := (slice_preserving.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae a
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod b),
    ae_restrict_mem (show MeasurableSet (band h (SI.light*Λ)) from measurableSet_Ioo)]
    with η p hη
  filter_upwards [ae_restrict_of_ae p,ae_restrict_mem (show MeasurableSet (disk h (SI.light*Λ))
    from measurableSet_ball)] with q e hq
  obtain ⟨_,inside,far⟩ := db η hη q hq
  have f {u : ℝ} (b : u ≤ 23) : slice (q,η) ∉ MeteredRun.collar v (SI.light*Λ) (SI.light*u) :=
    fun g => far (cthickening_mono (mul_le_mul_of_nonneg_left b light_pos.le) _ g)
  exact ⟨e.1 (f (by norm_num)),e.2 (w.gap (subset_closure (v.dom.nested inside)))
    (f (by linarith [(sub ht).2]))⟩

theorem protected_cut (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ph : 0 < h) (ready : Ready v W h Λ) (cb : CollarBound v M Λ)
    (db : DiskBand v h (SI.light*Λ)) (ct : T.Countable) (sub : T ⊆ Icc (0:ℝ) 10) :
    ∃ η ∈ band h (SI.light*Λ), GoodCut r T η ∧ FrozenDisk r h T η ∧
      throughput r η ≤ (5 * cap ε P N L * M / h) * (SI.light*Λ) :=
  fixed_cut_with r w he ph ready cb ct sub (frozen_disks r w he ready.1 db ct sub)


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
