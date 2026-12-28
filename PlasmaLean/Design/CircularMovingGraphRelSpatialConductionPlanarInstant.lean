/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSections

/-! # Dominated convergence for the instantaneous meridional current -/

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

def readCut (F : ℝ → ℝ → ℝ) (t : ℝ) := ∫ s, recovered (F s) t ∂angles

def rawCut (F : ℝ → ℝ → ℝ) (t : ℝ) := ∫ s, F s t ∂angles

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {A B : ℝ → ℝ → ℝ}
    {τ b c : ℝ}

variable (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    {α : Fin 6 → ℝ}

variable {F : ℝ → ℝ → ℝ} {φ : ℝ}

theorem regular (m : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (pos : ∀ i, 0 ≤ α i)
    (f : CappedCut w x y e M P D Z L C par α φ F) :
    sectionRegular F := by
  intro s hs
  obtain ⟨r,_,_,eq⟩ := f s hs
  obtain ⟨a,b,_⟩ := trace_selected w x y r m hc hq hz cap pos
  rw [eq]
  exact ⟨_,a,b⟩

theorem recovered_limit (m : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (pos : ∀ i, 0 ≤ α i)
    (f : CappedCut w x y e M P D Z L C par α φ F) {s : ℝ} (hs : s ∈ Icc 0 (2*π)) :
    Tendsto (fun h => recovered (F s) h / h^2) (𝓝[>] 0)
      (𝓝 (coefficient w x y e (s,φ))) := by
  obtain ⟨r,_,_,eq⟩ := f s hs
  obtain ⟨a,b,v⟩ := trace_selected w x y r m hc hq hz cap pos
  rw [eq]
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 10))] with h ph ht
  rw [recovered,(read_limit a b ⟨ph,ht⟩).limUnder_eq]

theorem recovered_bound (m : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (pos : ∀ i, 0 ≤ α i) (pc : 0 ≤ C)
    (f : CappedCut w x y e M P D Z L C par α φ F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h ∈ Ioo (0:ℝ) 10, ∀ s ∈ Icc 0 (2*π),
      |recovered (F s) h| ≤ A * h^2 := by
  have sing : Pulse.Sample.Singular L (fun i s => α i/s^3) :=
    fun i => ⟨α i,Bath.AngleTest.inverse_cube _ (pos i)⟩
  obtain ⟨K,pK,u⟩ := drive_bound w.a.p par e M P D 10 pc sing
  obtain ⟨R,pR,a⟩ := bounded_speed w.wall.reg w.i w.v.dom.inner w.wall.first φ
  obtain ⟨S,pS,b⟩ := bounded_speed w.wall.reg w.o w.v.dom.outer w.wall.last φ
  refine ⟨R*K+S*K,by positivity,?_⟩
  intro t ht s hs
  obtain ⟨r,p,q,j⟩ := f s hs
  obtain ⟨c,v,_⟩ := trace_selected w x y r m hc hq hz cap pos
  rw [j,recovered,(read_limit c v ht).limUnder_eq,continuousTrace,Pair.trace,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _),
    mul_assoc R,mul_assoc S]
  have k := Ioo_subset_Icc_self ht
  exact add_le_add (mul_le_mul (a s hs) (u r.first p t k) (abs_nonneg _) pR)
    (mul_le_mul (b s hs) (u r.last q t k) (abs_nonneg _) pS)

/-- A jointly measurable choice of raw current suffices. There is no
regularity hypothesis on how the kinetic phases depend on angle.
The meridional current is evaluated at almost every time, with
the asymptotic holding for the indicated representative. -/
theorem instantaneous (m : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (pos : ∀ i, 0 ≤ α i) (pc : 0 ≤ C)
    (f : CappedCut w x y e M P D Z L C par α φ F) (meas : measurableCut F) :
    rawCut F =ᵐ[volume.restrict (Ioc (0:ℝ) 10)] readCut F ∧
    Tendsto (fun h => readCut F h / h^2) (𝓝[>] 0) (𝓝 (launchImpulse w x y e 1 φ)) := by
  have k := regular w x y m hc hq hz cap pos f
  refine ⟨(section_equality meas k).mono (fun _ p => integral_congr_ae p),?_⟩
  obtain ⟨A,_,u⟩ := recovered_bound w x y m hc hq hz cap pos pc f
  have j : Integrable (fun _ => A) angles :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have eq : (∫ s, coefficient w x y e (s,φ) ∂angles) = launchImpulse w x y e 1 φ := by
    rw [angles,← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π)]
    rfl
  have ev : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 10 :=
    by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0:ℝ) < 10))] with h ph ht
      exact ⟨ph,ht⟩
  rw [← eq]
  simp only [readCut,← integral_div]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => A) _ _ j
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact recovered_limit w x y m hc hq hz cap pos f (Ioc_subset_Icc_self hs)
  · filter_upwards [ev] with h ph
    simp only [div_eq_mul_inv]
    exact (recovered_meas meas ph k).mul_const _
  filter_upwards [ev] with h ph
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos ph.1),div_le_iff₀ (sq_pos_of_pos ph.1)]
  exact u h ph s (Ioc_subset_Icc_self hs)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
