/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteFlux

/-! # Full-duration weak balance on a dilated spatial domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {k R t : ℝ} {W : Set Space}

/-- The duration is in seconds. The momentum variable and cap are
unchanged. All spatial probes live on the physical measurement domain. -/
def Weak (W : Set Space) (T R : ℝ) (d s : PhaseMoment.Field ℝ)
    (j : PhaseMoment.Field Space) : Prop :=
  ∀ g : Space → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ W →
    ∀ u ∈ Icc (0:ℝ) T, ∀ v ∈ Icc (0:ℝ) T,
    tested R d (scalar g) v - tested R d (scalar g) u =
      ∫ t in u..v, tested R s (scalar g) t + tested R j (fderiv ℝ g) t

theorem scaled_integral (p : 0 < k) (f g : ℝ → ℝ) (u v : ℝ) :
    (∫ t in u..v, k * f (t/k) + k * g (t/k)) =
      k^2 * ∫ t in u/k..v/k, f t + g t := by
  simp_rw [← mul_add]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t => f t + g t) p.ne',smul_eq_mul,sq,mul_assoc]

theorem weak {d s : PhaseMoment.Field ℝ} {j : PhaseMoment.Field Space}
    (p : 0 < k) (md : Major R d) (ms : Major R s) (mj : Major R j)
    (w : PhaseMoment.Equation W R d s j) :
    Weak (region k W) (k*10) R (pull k k⁻¹ d) (pull k (k⁻¹^2) s) (pull k k⁻¹ j) := by
  intro a c h m u hu v hv
  obtain ⟨b,q,l,_⟩ := probe_scale p c h m
  have f := w _ b q l _ (clock_time p hu) _ (clock_time p hv)
  have i : k^3*k⁻¹ = k^2 := by field_simp
  have o : k^3*(k⁻¹^2) = k := by field_simp
  simp_rw [scalar_test p c h md,scalar_test p c h ms,flux_test p c h mj,i,o]
  rw [← mul_sub,f,scaled_integral p (tested R s (scalar (probe k a)))
    (tested R j (fderiv ℝ (probe k a)))]

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
