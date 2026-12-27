/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitStopped

/-! # Iterated integrals on actual pulse cells -/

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

/-- Restriction to a space-time patch in iterated, time and space,
coordinates. -/
def patch (K : Set Spacetime) (g : ℝ → Space → ℝ) (t : ℝ) (x : Space) :=
  K.indicator (fun _ => g t x) (WithLp.toLp 2 (t,x))

/-- From a jointly measurable representative to the original iterated
density. The latter needs only iterated a.e. identification. -/
theorem patch_integral (p : 0 ≤ T) (m : MeasurableSet K) (s : K ⊆ Mild.Pulse.slab T)
    (h : IntegrableOn f K) (e : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      f (WithLp.toLp 2 (t,x)) = g t x) :
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (patch K g t)) ∧
    IntervalIntegrable (fun t => ∫ x, patch K g t x) volume 0 T ∧
    (∫ t in (0:ℝ)..T, ∫ x, patch K g t x) = ∫ y in K, f y := by
  let A := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toHomeomorph
  have mp : MeasurePreserving A volume volume := WithLp.volume_preserving_toLp ℝ Space
  have j := (integrable_indicator_iff m).mpr h
  have l := (mp.integrable_comp j.aestronglyMeasurable).mpr j
  rw [Measure.volume_eq_prod] at l
  let J (t : ℝ) (x : Space) := K.indicator f (A (t,x))
  have a : ∀ᵐ t ∂volume.restrict (Ioc 0 T), patch K g t =ᵐ[volume] J t := by
    filter_upwards [e] with t b
    filter_upwards [b] with x d
    change K.indicator _ (WithLp.toLp 2 (t,x)) = K.indicator f (WithLp.toLp 2 (t,x))
    by_cases u : WithLp.toLp 2 (t,x) ∈ K
    · rw [indicator_of_mem u,indicator_of_mem u,d]
    · rw [indicator_of_notMem u,indicator_of_notMem u]
  have v : (fun t => ∫ x, patch K g t x) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t => ∫ x, J t x := a.mono fun _ d => integral_congr_ae d
  refine ⟨?_,(intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr
    (l.integral_prod_left.integrableOn.congr_fun_ae v.symm),?_⟩
  · filter_upwards [a,ae_restrict_of_ae l.prod_right_ae] with t b k
    exact k.congr b.symm
  rw [intervalIntegral.integral_of_le p,integral_congr_ae v,← integral_indicator m,
    ← mp.integral_comp A.measurableEmbedding (K.indicator f),Measure.volume_eq_prod,
    integral_prod (fun x => K.indicator f (A x)) l]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t t₀
  have y (x : Space) : A (t,x) ∉ K := fun r => t₀ (Ioo_subset_Ioc_self (s r))
  simp [J,y]

/-- A strongly convergent sequence of tested cells gives convergence
of the actual time-space integrals on a measurable pulse patch. -/
theorem StrongScalar.patch_limit {a : ℕ → Spacetime → ℝ} {b : ℕ → ℝ → Space → ℝ}
    (h : StrongScalar (volume.restrict K) a f) (p : 0 ≤ T) (m : MeasurableSet K)
    (s : K ⊆ Mild.Pulse.slab T)
    (e : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      a n (WithLp.toLp 2 (t,x)) = b n t x) :
    Tendsto (fun n => ∫ t in (0:ℝ)..T, ∫ x, patch K (b n) t x) atTop (𝓝 (∫ y in K, f y)) := by
  simp_rw [fun n => (patch_integral p m s (h.seq n) (e n)).2.2]
  exact h.integral

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
