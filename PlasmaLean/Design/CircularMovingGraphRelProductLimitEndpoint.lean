/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitVacuum
public import PlasmaLean.Design.CircularMovingGraphRelCapSample

/-! # Space-time integrals with variable upper limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

open Average (Spacetime)

variable {T : ℝ} {K : Set Spacetime} {f : Spacetime → ℝ} {g : ℝ → Space → ℝ}

/-- A fixed patch may extend beyond the terminal time of an approximant.
Only its representative is extended by zero beyond that time. -/
theorem endpoint_integral (p : 0 ≤ T) (m : MeasurableSet K)
    (h : IntegrableOn f K) (z : ∀ y ∉ Mild.Pulse.slab T, f y = 0)
    (e : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, f (WithLp.toLp 2 (t,x)) = g t x) :
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (patch K g t)) ∧
    IntervalIntegrable (fun t => ∫ x, patch K g t x) volume 0 T ∧
    (∫ t in (0:ℝ)..T, ∫ x, patch K g t x) = ∫ y in K, f y := by
  have k : MeasurableSet (Mild.Pulse.slab T) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ Space).measurable
  let J := K ∩ Mild.Pulse.slab T
  have a : ∀ᵐ t ∂volume.restrict (Ioc 0 T), patch K g t = patch J g t := by
    have v : ∀ᵐ t ∂volume, t ≠ T := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae v] with t l n
    funext x
    have y : WithLp.toLp 2 (t,x) ∈ Mild.Pulse.slab T := ⟨l.1,lt_of_le_of_ne l.2 n⟩
    unfold patch
    by_cases q : WithLp.toLp 2 (t,x) ∈ K
    · rw [indicator_of_mem q,indicator_of_mem (show WithLp.toLp 2 (t,x) ∈ J from ⟨q,y⟩)]
    · have b : WithLp.toLp 2 (t,x) ∉ J := fun e => q e.1
      rw [indicator_of_notMem q,indicator_of_notMem b]
  have d := patch_integral p (m.inter k) inter_subset_right (h.mono_set inter_subset_left) e
  have u : (fun t => ∫ x, patch K g t x) =ᵐ[volume.restrict (Ioc 0 T)]
      (fun t => ∫ x, patch J g t x) :=
    a.mono fun _ i => congrArg (fun v : Space → ℝ => ∫ x, v x) i
  have j : J.indicator f = K.indicator f := by
    ext x
    by_cases i : x ∈ Mild.Pulse.slab T
    · by_cases q : x ∈ K
      · rw [indicator_of_mem (show x ∈ J from ⟨q,i⟩),indicator_of_mem q]
      · have b : x ∉ J := fun e => q e.1
        rw [indicator_of_notMem b,indicator_of_notMem q]
    · simp [J,Set.indicator,i,z x i]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [a,d.1] with t v b
    rwa [v]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le p).mp d.2.1).congr_fun_ae u.symm)
  rw [intervalIntegral.integral_of_le p,integral_congr_ae u,
    ← intervalIntegral.integral_of_le p,d.2.2,← integral_indicator (m.inter k),j,
    integral_indicator m]

/-- Strong local convergence on the fixed patch yields the physical
iterated integral with each approximation's own upper time endpoint. -/
theorem StrongScalar.endpoint {T : ℕ → ℝ} {a : ℕ → Spacetime → ℝ}
    {b : ℕ → ℝ → Space → ℝ} (h : StrongScalar (volume.restrict K) a f)
    (p : ∀ n, 0 ≤ T n) (m : MeasurableSet K)
    (z : ∀ n y, y ∉ Mild.Pulse.slab (T n) → a n y = 0)
    (e : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 (T n)), ∀ᵐ x : Space,
      a n (WithLp.toLp 2 (t,x)) = b n t x) :
    Tendsto (fun n => ∫ t in (0:ℝ)..T n, ∫ x, patch K (b n) t x)
      atTop (𝓝 (∫ y in K, f y)) := by
  simp_rw [fun n => (endpoint_integral (p n) m (h.seq n) (z n) (e n)).2.2]
  exact h.integral

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
