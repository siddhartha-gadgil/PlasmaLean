/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetDerivative

/-! # The first-order phase term inherits the momentum support of the solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular
variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}
  {r : Measurement dc} {f : ℝ → Species.Phase → ℝ} {H : Species.Phase → ℝ}

def exteriorSlab (L : ℝ) : Set Species.Phase := Prod.snd ⁻¹' (CapLocal.slab L)ᶜ

theorem exterior_meas (L : ℝ) : MeasurableSet (exteriorSlab L) :=
  ((CapLocal.slab_compact L).measurableSet.compl.preimage measurable_snd)

theorem exterior_zero {g : Species.Phase → ℝ} (i : MemLp g 2 Species.ν)
    (h : ∀ᵐ z, ∀ᵐ m ∂Species.μ, m.2 ∉ closedBall (0:Space) L → g (z,m) = 0) :
    ∀ᵐ y ∂Species.ν, y ∈ exteriorSlab L → g y = 0 := by
  let w := i.aestronglyMeasurable.aemeasurable
  have m : MeasurableSet {y | y ∈ exteriorSlab L → w.mk g y = 0} := by
    simp only [imp_iff_not_or]
    exact (exterior_meas L).compl.union (measurableSet_eq_fun w.measurable_mk measurable_const)
  have n : ∀ᵐ y ∂Species.ν, y ∈ exteriorSlab L → w.mk g y = 0 := by
    apply (Measure.ae_prod_iff_ae_ae m).mpr
    filter_upwards [h,Measure.ae_ae_of_ae_prod w.ae_eq_mk] with z p b
    filter_upwards [p,b] with y a c d
    exact c.symm.trans (a (fun u => d ⟨trivial,u⟩))
  filter_upwards [n,w.ae_eq_mk] with y b p c
  exact p.trans (b c)

theorem closed_support {g : ℝ → Species.Phase → ℝ}
    (m : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      ∀ᵐ y ∂Species.ν, y ∈ exteriorSlab L → g t y = 0)
    (h : Tendsto (fun t => eLpNorm (g t - H) 2 Species.ν) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ y ∂Species.ν, y ∈ exteriorSlab L → H y = 0 := by
  have z : eLpNorm ((exteriorSlab L).indicator H) 2 Species.ν = 0 := by
    by_contra r
    have e := h.eventually (gt_mem_nhds (pos_of_ne_zero r))
    obtain ⟨δ,p,q⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp e
    have k : 0 < min δ 10 := lt_min p (by norm_num)
    obtain ⟨s,w,v⟩ := (Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp m)).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.mpr k)
    have j := w ⟨v.1,v.2.le.trans (min_le_right _ _)⟩
    have a : (exteriorSlab L).indicator (g s - H) =ᵐ[Species.ν] -((exteriorSlab L).indicator H) := by
      filter_upwards [j] with y a
      by_cases u : y ∈ exteriorSlab L
      · simp [indicator_of_mem u,a u]
      simp [indicator_of_notMem u]
    have b := eLpNorm_indicator_le (p:=2) (μ:=Species.ν) (g s - H)
      (exterior_meas L).nullMeasurableSet
    rw [eLpNorm_congr_ae a,eLpNorm_neg] at b
    exact b.not_gt (q ⟨v.1,v.2.le.trans (min_le_left _ _)⟩)
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp z] with y a e
  rwa [indicator_of_mem e,Pi.zero_apply] at a

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
