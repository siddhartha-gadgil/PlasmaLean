/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarDominating

/-! # Commuting the angular integral with the kinetic opening limit -/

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

def angles : Measure ℝ := volume.restrict (Ioc 0 (2*π))

def measurableCut (F : ℝ → ℝ → ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry F)
    (angles.prod (volume.restrict (Ioc (0:ℝ) 10)))

variable {F : ℝ → ℝ → ℝ}

theorem measurableCut.interval (m : measurableCut F)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 10) :
    AEStronglyMeasurable (fun s => ∫ t in Ioc a b, F s t) angles := by
  have y := m.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_mono_set _ (Ioc_subset_Ioc ha hb)))
  exact y.integral_prod_right'

theorem measurableCut.average (m : measurableCut F) (ht : h ≤ 10) :
    AEStronglyMeasurable (fun s => averaged (F s) h) angles := by
  simp only [averaged,div_eq_mul_inv]
  exact (m.interval le_rfl ht).mul_const _

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {A B : ℝ → ℝ → ℝ}
    {τ b c : ℝ}

variable (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    {α : Fin 6 → ℝ}

variable {φ : ℝ}

theorem cut_converges (m : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (pos : ∀ i, 0 ≤ α i) (pc : 0 ≤ C)
    (f : CappedCut w x y e M P D Z L C par α φ F) (he : e ≠ 0)
    (meas : ∀ᶠ h in 𝓝[>] 0, AEStronglyMeasurable (fun s => averaged (F s) h) angles) :
    Tendsto (fun h => (∫ s in (0:ℝ)..2*π, ∫ t in Ioc 0 h, F s t) / h^3)
      (𝓝[>] 0) (𝓝 (launchImpulse w x y e 1 φ / 3)) := by
  obtain ⟨A,_,u⟩ := dominating w x y m hc hq hz cap pos φ e D pc
  have k := (current_cut_limit w x y m hc hq hz cap pos
    (CappedCut.current w x y f) he).1
  have j : Integrable (fun _ => A) angles :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have po : (0:ℝ) ≤ 2*π := by positivity
  have eq : (∫ s, coefficient w x y e (s,φ)/3 ∂angles) = launchImpulse w x y e 1 φ / 3 := by
    rw [angles,integral_div,← intervalIntegral.integral_of_le po]
    rfl
  rw [← eq]
  have j₁ (h : ℝ) : (∫ s in (0:ℝ)..2*π, ∫ t in Ioc 0 h, F s t) / h^3 =
      ∫ s, averaged (F s) h ∂angles := by
    rw [intervalIntegral.integral_of_le po,← integral_div]
    rfl
  simp_rw [j₁]
  apply tendsto_integral_filter_of_dominated_convergence (F:=fun h s => averaged (F s) h)
    (μ:=angles) (fun _ => A) meas _ j
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact k s (Ioc_subset_Icc_self hs)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 10))] with h ph ht
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  exact u F f h ⟨ph,(show h < 10 from ht).le⟩ s (Ioc_subset_Icc_self hs)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
