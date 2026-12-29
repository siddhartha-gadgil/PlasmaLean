/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterProduct

/-! # Thin material tests with arbitrary trace and bounded scalar cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Affine

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d e : ℝ × Space} {c : Space}


structure Thin (D K : Set Space) (χ : ℕ → Space → ℝ) : Prop where
  regular : ∀ n, ContDiff ℝ 1 (χ n)
  bound : ∀ n x, χ n x ∈ Icc (0:ℝ) 1
  inner : ∀ n, EqOn (χ n) 0 (closure D)
  outer : ∀ n, EqOn (χ n) 1 K
  vanishes : ∀ x ∉ K, ∀ᶠ n in atTop, χ n x = 0

theorem thin {K : Set Space} (k : IsCompact K) (m : K ⊆ (closure D)ᶜ) (n : K.Nonempty) :
    ∃ χ, Thin D K χ := by
  have i (j : ℕ) := exists_contDiff_support_eq_eq_one_iff (n:=1)
    ((isClosed_closure (s:=D)).isOpen_compl.inter isOpen_thickening) k.isClosed
    (subset_inter m (self_subset_thickening (show (0:ℝ) < 1/(j+1:ℝ) by positivity) K))
  choose χ c b r f using i
  refine ⟨χ,fun n => by simpa using c n,fun n x => b n (mem_range_self x),?_,
    fun n x hx => (f n x).mp hx,?_⟩
  · intro j x hx
    change χ j x = 0
    by_contra y
    have g : x ∈ Function.support (χ j) := y
    exact ((r j).subset g).1 hx
  intro x hx
  have q : 0 < infDist x K := (k.isClosed.notMem_iff_infDist_pos n).mp hx
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds q)] with i hi
  by_contra y
  have g : x ∈ Function.support (χ i) := y
  exact hi.not_ge ((mem_thickening_iff_infDist_lt n).mp ((r i).subset g).2).le

theorem Thin.limit {K : Set Space} {χ : ℕ → Space → ℝ} (l : Thin D K χ)
    (null : volume K = 0) (h : IntegrableOn φ E) :
    Tendsto (fun n => ∫ x in E, χ n x * φ x) atTop (𝓝 0) := by
  have i : ∀ n, ∀ᵐ x ∂volume.restrict E, ‖χ n x * φ x‖ ≤ ‖φ x‖ := by
    intro n
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (l.bound n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (l.bound n x).2
  have j : ∀ᵐ x ∂volume.restrict E, Tendsto (fun n => χ n x * φ x) atTop (𝓝 0) := by
    have n : ∀ᵐ x ∂volume, x ∉ K := ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using null)
    filter_upwards [ae_restrict_of_ae n] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [l.vanishes x hx] with n hn
    rw [hn,zero_mul]
  simpa only [integral_zero,Pi.mul_apply] using tendsto_integral_of_dominated_convergence
    (f := fun _ => (0:ℝ)) _ (fun n =>
      (l.regular n).continuous.aestronglyMeasurable.mul h.aestronglyMeasurable) h.norm i j

theorem vector_lift (a : Side D B) (g : Regular R) (j : Oriented R t D)
    (c : ContDiff ℝ 1 X) (μ p γ : ℝ) :
    ∃ V, ContDiff ℝ 1 V ∧ EqOn V (surfaceVector B R μ p γ t X) (closure D) := by
  obtain ⟨Ω,o,s,b⟩ := a.ext
  let U := Ω ∩ {x | 0 < Material.J R t x}
  have i : ContDiff ℝ 1 (Material.J R t) :=
    (smooth_J g).comp (contDiff_const.prodMk contDiff_id)
  have l : IsOpen U := o.inter (isOpen_lt continuous_const i.continuous)
  have m : closure D ⊆ U := fun x hx => ⟨s hx,j x hx⟩
  have w : ContDiffOn ℝ 1 (surfaceVector B R μ p γ t X) U := fun x hx =>
    (surface_smooth hx.2 g (b.contDiffAt (o.mem_nhds hx.1)) c μ p γ).contDiffWithinAt
  obtain ⟨V,v,_,e⟩ := cut_regular a.cp l m (by norm_num) w
  exact ⟨V,v,fun x hx => (e x hx).self_of_nhds⟩

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
