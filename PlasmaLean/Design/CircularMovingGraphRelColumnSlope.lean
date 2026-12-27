/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPair
public import PlasmaLean.Design.CircularMovingGraphRelColumnCancel
public import PlasmaLean.Design.CircularMovingGraphRelColumnCostCurrent

/-! # The null derivative of an actual regularized planar field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {s σ t x : ℝ} {j : Fin 3}

theorem Mode.speed (l : Mode σ j) : |σ| ≤ 1 :=
  l.elim Eq.le fun h => by rw [h.1,abs_zero]; exact zero_le_one

theorem Mode.travel (l : Mode σ j) (p : s ∈ Icc 0 t) :
    |σ*(t-s)| ≤ t := by
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr p.2)]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr p.2) l.speed).trans
    (sub_le_self _ p.1)

theorem Mode.pos (l : Mode σ j) (p : s ∈ Icc 0 t) (x : ℝ) :
    |x-σ*(t-s)| ≤ |x|+t := (abs_sub _ _).trans (add_le_add_right (l.travel p) _)


variable {T ρ M N P R δ W h b : ℝ}
    {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {p : 0 ≤ T} {k : MaxwellGroup.Kernel} {D : Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}


variable (sl : Slab axis T b W x₀ u₀ D) (unit : k.UnitAt h) (small : h ≤ 1) (pd : 0 < δ)
    (r : Model m q pm k p D axis W (ρ+δ⁻¹) M N P R (a.gain hr δ) x₀ u₀ u f)

include sl unit small pd r


theorem Slab.ray_derivative (sf : Supported T f) (l : Mode σ j)
    (ht : t ∈ Icc 0 T) (d : |x|+t+1 < b) :
    HasDerivAt (fun y => Planar.Line.driven σ (fun z => r.signal z j) (t,y))
      (∫ s in (0:ℝ)..t, Pulse.moment (gradientW m q σ j t (slideχ (four k) (-x))) s (f s)) x := by
  have a := four_bump unit
  have e := line_derivative (q := q) (σ := σ) (j := j) pm sf r.equation.cont
    a.regular a.compact ht (-x)
  have h := (e.scomp x (hasDerivAt_id' x).neg).neg
  rw [neg_smul,one_smul,neg_neg] at h
  apply h.congr_of_eventuallyEq
  have v : ∀ᶠ y : ℝ in 𝓝 x, |y|+t+1 < b :=
    (show Continuous (fun y : ℝ => |y|+t+1) by fun_prop).continuousAt.eventually
      (gt_mem_nhds d)
  filter_upwards [v] with y hy
  change Planar.Line.driven _ _ _ = -(∫ s in (0:ℝ)..t,
    Pulse.moment (lineW m q σ j t (slideχ (four k) (-y))) s (f s))
  rw [Planar.Line.driven,intervalIntegral.integral_of_le ht.1]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have v := Ioc_subset_Icc_self hs
  exact sl.signal_ray unit small pd r (Icc_subset_Icc_right ht.2 v)
    (by linarith [l.pos v y] : |y-σ*(t-s)|+1 ≤ b) j

theorem Slab.parallel (hs : s ∈ Icc 0 T) :
    Parallel (f s) (b+3) :=
  fun y e a => (sl.transverse unit small pd r y e (by linarith [sl.radius]) hs).1

omit sl in
theorem Model.outside {Z : ℝ}
    (off : ∀ᵐ z ∂ν, z.1 ∉ band axis R Z → x₀ z = 0)
    (pz : 0 ≤ Z) (l : Mode σ j) (ht : t ∈ Icc 0 T) (d : Z+5+t < |x|) :
    HasDerivAt (fun y => Planar.Line.driven σ (fun z => r.signal z j) (t,y)) 0 x := by
  apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds d)] with y hy
  rw [Planar.Line.driven,neg_eq_zero]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  have z := r.normal pd off pz axis_norm (Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hs))
  have v : |y| ≤ |y-σ*(t-s)| + (t-s) := by
    have w := abs_sub_le y (y-σ*(t-s)) 0
    rw [sub_zero,sub_zero,sub_sub_cancel,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2)] at w
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr hs.2) l.speed]
  rw [r.signal_off unit z.2 (y := y-σ*(t-s)) (by linarith)]
  rfl

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
