/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAxisAuditPersistence
public import PlasmaLean.Design.CircularMovingGraphSolidPair

/-! # A cylindrical primitive on a Euclidean section disk -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology Interval
open Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Persist
namespace Persist
open GraphMetric

namespace BandAction

abbrev Cyl := ℝ × Plane
def tube (a : ℝ) : Set Cyl := {q | q.2.1^2 + q.2.2^2 < a^2}

theorem open_tube (a : ℝ) : IsOpen (tube a) :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem slice {a t x y z : ℝ} (h : (t,x,y) ∈ tube a) (r : |z| ≤ |y|) :
    (t,x,z) ∈ tube a := by
  have e : z^2 ≤ y^2 := sq_le_sq.mpr r
  exact lt_of_le_of_lt (add_le_add_right e _) h

def vertical (ρ : Cyl → ℝ) (q : Cyl) := ∫ z in (0:ℝ)..q.2.2, ρ (q.1,q.2.1,z)

theorem vertical_smooth {a : ℝ} {ρ : Cyl → ℝ} (h : ∀ q ∈ tube a, ContDiffAt ℝ 2 ρ q)
    {q : Cyl} (m : q ∈ tube a) :
    ContDiffAt ℝ 2 (vertical ρ) q ∧ fderiv ℝ (vertical ρ) q (0,0,1) = ρ q := by
  let F (y : Cyl) (t : ℝ) := ρ (y.1,y.2.1,y.2.2*t)
  have eq : vertical ρ = fun y => y.2.2 * ∫ t in Ioc (0:ℝ) 1, F y t := by
    funext y
    simpa only [vertical,F,mul_zero,add_zero,mul_one,smul_eq_mul,
      intervalIntegral.integral_of_le zero_le_one] using
      (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
        (fun t => ρ (y.1,y.2.1,t)) y.2.2 0).symm
  have reg : ContDiffOn ℝ 2 (Function.uncurry F) (tube a ×ˢ Icc (0:ℝ) 1) := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have mem := slice hy (z := y.2.2*t) (by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (abs_nonneg _) ht.2)
    exact ((h _ mem).comp (y,t)
      (f := fun p : Cyl × ℝ => (p.1.1,p.1.2.1,p.1.2.2*p.2)) (by fun_prop)).contDiffWithinAt
  have hi := ContDiffOn.parametric_integral (μ := volume) (f := F) (𝕜 := ℝ)
    (n := 2) (open_tube a) isCompact_Icc Ioc_subset_Icc_self reg measure_Ioc_lt_top.ne
  have sm : ContDiffAt ℝ 2 (vertical ρ) q := by
    rw [eq]
    exact (contDiffAt_snd.comp q contDiffAt_snd).mul (hi.contDiffAt ((open_tube a).mem_nhds m))
  refine ⟨sm,?_⟩
  let U := {t : ℝ | (q.1,q.2.1,t) ∈ tube a}
  have ou : IsOpen U := (open_tube a).preimage
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have c : ContinuousOn (fun t => ρ (q.1,q.2.1,t)) U := by
    intro t ht
    exact ((h _ ht).continuousAt.comp (f := fun z => (q.1,q.2.1,z))
      (by fun_prop)).continuousWithinAt
  have sub : [[(0:ℝ),q.2.2]] ⊆ U := by
    intro t ht
    apply slice m
    rcases mem_uIcc.mp ht with ht|ht
    · rw [abs_of_nonneg ht.1]; exact ht.2.trans (le_abs_self _)
    · rw [abs_of_nonpos ht.2]; exact (neg_le_neg ht.1).trans (neg_le_abs _)
  have ft := intervalIntegral.integral_hasDerivAt_right (c.mono sub).intervalIntegrable
    (c.stronglyMeasurableAtFilter ou q.2.2 m) (c.continuousAt (ou.mem_nhds m))
  have line : HasDerivAt (fun t : ℝ => (q.1,q.2.1,t)) ((0,0,1) : Cyl) q.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have d : HasFDerivAt (vertical ρ) (fderiv ℝ (vertical ρ) q) (q.1,q.2.1,q.2.2) :=
    (sm.differentiableAt (by norm_num)).hasFDerivAt
  have e := d.comp_hasDerivAt q.2.2 line
  change HasDerivAt (vertical ρ ∘ fun t : ℝ => (q.1,q.2.1,t)) (ρ q) q.2.2 at ft
  exact e.unique ft

end BandAction

end Persist
end PlasmaLean.Circular.Construction.Flow
