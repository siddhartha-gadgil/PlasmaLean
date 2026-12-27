/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedTest
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedError
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateInitial

/-! # Absolute continuity of the two-point functional in the density and source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Absorption

open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal

variable {T η P L : ℝ} {S : Set Y} {W W' : ℝ → Y × Y → ℝ}
    {V : ℝ → Y → Y} {U Q : ℝ → Y → ℝ}

theorem phi_lipschitz {s : ℝ} (p : 0 < s) (x y : ℝ) :
    |phi s x - phi s y| ≤ |x-y| := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=phi s) (f':=n s) (C:=1) (fun t _ => (phi_d p t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs]; exact n_bound p t) (mem_univ y) (mem_univ x)
  simpa only [one_mul,Real.norm_eq_abs] using h

theorem increment_sub (η : ℝ) (F G : Y → ℝ) (x : Y × Y) :
    increment η F x - increment η G x = increment η (fun y => F y-G y) x := by
  rw [increment,increment,increment]
  ring

theorem principal_difference (α η : ℝ) (W W' : Y × Y → ℝ) (V : Y → Y)
    (F G U Q : Y → ℝ) (x : Y × Y) :
    |principal α η W W' V F G x - principal α η W W' V U Q x| ≤
      |adjoint α η W W' V x| * |increment η (fun y => F y - U y) x| +
      |W x| * |increment η (fun y => G y - Q y) x| := by
  rw [principal,principal,add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,← increment_sub,← increment_sub]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (phi_lipschitz (radius_pos η x.1) _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (abs_nonneg _))

namespace Test

variable (a : Test T η P L S W W')
include a

theorem principal_off (α : ℝ) (V : Y → Y) (U Q : Y → ℝ) {t : ℝ}
    (h : t ∈ Icc 0 T) (x : Y × Y) (e : x ∉ S ×ˢ S) :
    principal α η (W t) (W' t) V U Q x = 0 := by
  rw [principal,a.adjoint_off α V h _ e,(a.off t h _ e).1,zero_mul,zero_mul,zero_add]

theorem principal_integrable (α : ℝ) (v : Confined T V) (u : Confined T U)
    (q : Confined T Q) :
    Integrable (fun z : ℝ × Y × Y =>
        principal α η (W z.1) (W' z.1) (V z.1) (U z.1) (Q z.1) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) :=
  (a.principal_confined α v u q).joint (a.compact.prod a.compact)
    (fun _ h => a.principal_off α _ _ _ h)

end Test

/-- An integrable pointwise majorant whose iterated integral vanishes
also controls the absolute error over the full product. -/
theorem paired_control {F H : ℕ → ℝ → Y × Y → ℝ}
    (m : ∀ i, Integrable (Function.uncurry (F i)) ((volume.restrict (Ioc 0 T)).prod volume))
    (l : ∀ i, Integrable (Function.uncurry (H i)) ((volume.restrict (Ioc 0 T)).prod volume))
    (b : ∀ i t x, |F i t x| ≤ H i t x)
    (z : Tendsto (fun i => ∫ t in Ioc 0 T, ∫ x, H i t x) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t in Ioc 0 T, ∫ x, |F i t x|) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
    (fun i => integral_nonneg fun t => integral_nonneg fun x => abs_nonneg _) ?_
  intro i
  exact ((integral_prod _ (m i).abs).symm.le.trans
    (integral_mono (m i).abs (l i) (fun y => b i y.1 y.2))).trans_eq (integral_prod _ (l i))

end Absorption
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
