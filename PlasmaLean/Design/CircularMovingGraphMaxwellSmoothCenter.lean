/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothMove
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothReal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Moving-center Maxwell limits from strong convergence of local currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff



open Metric
open scoped ENNReal



namespace Kernel

variable {S T : ℝ} {p : 0 ≤ S} {k : Kernel}
    {U : State} {A : History S → Currents S} {u : History S}

def centered (c : Space) (p : 0 ≤ S) (k : Kernel) (J : Currents S) (t : ℝ) :=
  -k.source (relocated (-c) (J (projIcc 0 S p t)))

theorem centered_cont (c : Space) (p : 0 ≤ S) (k : Kernel) (J : Currents S) :
    Continuous (centered c p k J) :=
  (k.source_cont.comp ((relocated (-c)).continuous.comp
    (J.continuous.comp continuous_projIcc))).neg

theorem Solution.centered_history (r : k.Solution p U A u) (c : Space) {t : ℝ}
    (ht : t ∈ Icc 0 S) :
    moved (-c) (extend p u t) =
      forced (moved (-c) U) (centered c p k (A u)) t := by
  have a : extend p u t = forced U (extend p (k.drive (A u))) t := by
    simpa only [extend,projIcc_of_mem p ht] using r.equation ⟨t,ht⟩
  rw [a,moved_forced _ _ ((extend_cont p (k.drive (A u))).intervalIntegrable _ _)]
  congr 1
  funext s
  let j := A u (projIcc 0 S p s)
  change slide (-c) (-(k.source j)) = -k.source (relocated (-c) j)
  rw [map_neg]
  exact congrArg Neg.neg (k.moved_source (-c) j)

variable {τ : ℕ → ℝ} {p₀ : ∀ n, 0 ≤ τ n}
variable {K : ℕ → Kernel} {h : ℕ → ℝ} {c : ℕ → Space}
    {Y : ℕ → State} {F : ∀ n, History (τ n) → Currents (τ n)} {w : ∀ n, History (τ n)}
    {Z : ℕ → ℝ → State} {J : ℝ → State} {V : State} {a : Space} {R : ℝ}

theorem centered_limit (x : ∀ n, (K n).Solution (p₀ n) (Y n) (F n) (w n))
    (pt : 0 ≤ T) (s : ∀ᶠ n in atTop, T ≤ τ n)
    (m : ∀ n, (K n).UnitAt (h n)) (d : Tendsto h atTop (𝓝 0))
    (i : Tendsto (fun n => localization a (R+T) (moved (-c n) (Y n))) atTop
      (𝓝 (localization a (R+T) V)))
    (q : IntegrableOn J (Ioc 0 T))
    (l : ∀ n, IntegrableOn (fun t => ‖Z n t - J t‖) (Ioc 0 T))
    (r : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y, y ∈ ball a (R+T+1) →
      F n (w n) (projIcc 0 (τ n) (p₀ n) t) (c n+y) = Z n t y)
    (e : Tendsto (fun n => ∫ t in Ioc 0 T, ‖Z n t - J t‖) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n t => localization a R (moved (-c n) (extend (p₀ n) (w n) t)))
      (fun t => localization a R (forced V (fun s => -J s) t)) atTop (Icc 0 T) := by

  let G := fun n => centered (c n) (p₀ n) (K n) (F n (w n))
  have j := (intervalIntegrable_iff_integrableOn_Ioc_of_le pt).mpr q
  have a₀ : Tendsto (fun n => ∫ t in (0:ℝ)..T,
      ‖localization a (R+T) (G n t - -J t)‖) atTop (𝓝 0) := by
    have eq (z w : State) : ‖localization a (R+T) (-z - -w)‖ = ‖localization a (R+T) (z-w)‖ := by
      rw [neg_sub_neg,map_sub,map_sub,norm_sub_rev]
    simp only [G,centered,eq,
      intervalIntegral.integral_of_le pt]
    refine source_limit (a:=a) (R:=R+T)
      (J:=fun n t => relocated (-c n) (F n (w n) (projIcc 0 (τ n) (p₀ n) t))) m d q l ?_ e
    intro n
    filter_upwards [r n] with t u
    filter_upwards [u,relocated_ae (-c n) (F n (w n) (projIcc 0 (τ n) (p₀ n) t))] with y f b z
    rw [b,sub_neg_eq_add,add_comm y]
    exact f z
  have v := local_history_limit (fun n => (centered_cont (c n) (p₀ n) (K n) (F n (w n))).intervalIntegrable 0 T)
    j.neg i a₀
  rw [Metric.tendstoUniformlyOn_iff] at v ⊢
  intro ε hε
  filter_upwards [v ε hε,s] with n y g t ht
  rw [(x n).centered_history (c n) (Icc_subset_Icc_right g ht)]
  exact y t ht

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
