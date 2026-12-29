/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInwardSupport

/-! # Reference pressure and gradient bounds for rays with a first and last visit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank InnerProductSpace
open scoped Classical
namespace Mollifier.Inward
variable {O W : Set Space} {b : Surface O} {d : Space → ℝ}
variable {r h K M q t s : ℝ} {a x y z v : Space}
open Ray (times time_pos)
variable {D : Space → ℝ}


def cost (M K h : ℝ) := M*(4+8*K)/h

theorem cost_pos (m : 0 < M) (k : 0 < K) (u : 0 < h) : 0 < cost M K h := by
  unfold cost
  positivity

variable {f : Space → Space} (g : Geometry b d W h K) (ma : a ∈ frontier O)
  (mv : v ∈ pad d h a) (m : 0 < M) (p : r ∈ Ioc (0:ℝ) (h/4))
  (e : Residual.Estimates b r M f) (l : tsupport f ⊆ ball a (h/8))
  (i : q ∈ times) (yq : Ray.base q z v ∈ tsupport f) (j : s ∈ Icc q 1)
  (ys : Ray.base s z v ∈ tsupport f)

include g ma mv m p e l i yq j ys

theorem derivative_bound :
    ∫ t in Icc q s, ‖fderiv ℝ f (Ray.base t z v)‖ ≤ cost M K h := by
  have t := duration g ma mv i (l yq) j p.1 (supported e yq) (supported e ys)
  have a := (((e.smooth.continuous_fderiv (by simp)).comp_continuousOn
    (base_continuous z v)).norm.mono (Icc_subset_Icc i.1 j.2)).integrableOn_Icc (μ:=volume)
  apply (setIntegral_mono_on a (integrableOn_const (C:=M/r) measure_Icc_lt_top.ne)
    measurableSet_Icc fun t _ => e.derivative _).trans
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr j.1),smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right t (div_nonneg m.le p.1.le)).trans ?_
  unfold cost
  have k := g.pos
  have n := p.1
  field_simp
  linarith

theorem value_bound :
    ∫ t in Icc q s, ‖f (Ray.base t z v)‖ ≤ cost M K h * r * fraction r O z := by
  have t := duration g ma mv i (l yq) j p.1 (supported e yq) (supported e ys)
  have k := g.pos
  have n := p.1
  have b₀ := (range n O z).1
  have w : ∫ u in Icc q s, mass r (areaMeasure b) (Ray.base u z v) ≤
      4*fraction r O z/h := by
    rw [le_div_iff₀ k]
    linarith only [gains g ma mv i (l yq) j p,below g ma mv i (l yq) j p,
      (range n O (Ray.base q z v)).1]
  let A := fun t => mass r (areaMeasure b) (Ray.base t z v)
  have c := (base_continuous z v).mono (Icc_subset_Icc i.1 j.2)
  have a := (e.smooth.continuous.comp_continuousOn c).norm.integrableOn_Icc (μ:=volume)
  have u : IntegrableOn A (Icc q s) :=
    ((smooth_mass n).continuous.comp_continuousOn c).integrableOn_Icc
  have f₀ := u.const_mul r
  have j₀ : IntegrableOn (fun _ => fraction r O z) (Icc q s) :=
    integrableOn_const measure_Icc_lt_top.ne
  have m₀ (t : ℝ) (e₀ : t ∈ Icc q s) :
      ‖f (Ray.base t z v)‖ ≤ M * (r * A t + fraction r O z) :=
    (e.relative _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (below g ma mv i (l yq) ⟨e₀.1,e₀.2.trans j.2⟩ p)) m.le)
  apply (setIntegral_mono_on a ((f₀.add j₀).const_mul M) measurableSet_Icc m₀).trans
  erw [integral_const_mul,integral_add f₀ j₀,integral_const_mul,setIntegral_const,
    Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr j.1),smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left w n.le)
    (mul_le_mul_of_nonneg_right t b₀)) m.le).trans_eq (by unfold cost; ring)

end Mollifier.Inward

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
