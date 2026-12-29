/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupTraces

/-! # Kinetic energy measured against the trace of the launch stress -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved.Setup
open Mild Rel.Transfer PhotonCost Mollifier
open Rel.Kernel.Local.Reaction (species_ae)
open Mild.Pulse
open LaunchStress
open Average InnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn


variable {q : ℝ}

theorem trace_bound {m : ℝ} (hm : 0 < m) (p : Space) :
    (∑ i, stressTest m (frame i) (frame i) p) ∈ Icc (shellK m p) (2*shellK m p) := by
  have e : (∑ i, stressTest m (frame i) (frame i) p) =
      ⟪p,Rel.Profile.speedVector m p⟫ := by
    rw [← frame.sum_inner_mul_inner p]
    exact Finset.sum_congr rfl fun i _ => by simp only [stressTest,real_inner_comm p (frame i)]
  rw [e,show ⟪p,Rel.Profile.speedVector m p⟫ = 2*pressureAt m (shellK m p)
    from by rw [(Rel.Profile.physical_pair m p).1]; ring]
  have n := shellK_nonneg m p
  generalize shellK m p = t at *
  have a : 0 < 2*(m+t) := by positivity
  unfold pressureAt
  rw [mul_div_assoc',mem_Icc,le_div_iff₀ a,div_le_iff₀ a]
  constructor <;> nlinarith

def traceWeight (y : Flight.Species.Momentum) :=
  ∑ i, stressTest (masses y.1) (frame i) (frame i) y.2

theorem trace_moment (f : Flight.Species.Seed (charges q)) :
    particleTrace f.val = ∫ y, f.val y * traceWeight y ∂Flight.Species.μ := by
  unfold particleTrace traceWeight
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => paired_integrable f (frame i) (frame i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm,row_pair]

theorem heat_integrable (f : Flight.Species.Seed (charges q)) :
    Integrable (fun y => f.val y * shellK (masses y.1) y.2) Flight.Species.μ := by
  have c : Continuous (fun y : Flight.Species.Momentum => shellK (masses y.1) y.2) := by
    have cm : Continuous masses := continuous_of_discreteTopology
    unfold shellK
    fun_prop
  exact (f.cont.mul c).integrable_of_hasCompactSupport (μ:=Flight.Species.μ)
    f.compact.mul_right

theorem heat_integral {f : Flight.Species.Seed (charges q)} {u : Cell}
    (e : ∀ᵐ y ∂Flight.Species.μ, u y = f.val y) :
    totalHeat u = ∫ y, f.val y * shellK (masses y.1) y.2 ∂Flight.Species.μ := by
  have h := heat_integrable f
  rw [integral_prod _ h,integral_count,totalHeat]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [species_ae e i] with p hp
  rw [hp]

theorem trace_window {f : Flight.Species.Seed (charges q)} {u : Cell}
    (e : ∀ᵐ y ∂Flight.Species.μ, u y = f.val y) :
    particleTrace f.val ∈ Icc (totalHeat u) (2*totalHeat u) := by
  have h := heat_integrable f
  have j : Integrable (fun y => f.val y * traceWeight y) Flight.Species.μ := by
    simp_rw [traceWeight,Finset.mul_sum]
    exact integrable_finsetSum _ (fun i _ => paired_integrable f (frame i) (frame i))
  rw [trace_moment,heat_integral e,← integral_const_mul]
  refine ⟨integral_mono h j (fun y => ?_),?_⟩
  · exact mul_le_mul_of_nonneg_left (trace_bound (masses_pos y.1) _).1 (f.nonneg y)
  refine integral_mono j (h.const_mul _) fun y => ?_
  change f.val y * traceWeight y ≤ 2 * (f.val y * _)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (trace_bound (masses_pos y.1) _).2 (f.nonneg y)

end Matched.Resolved.Setup
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
