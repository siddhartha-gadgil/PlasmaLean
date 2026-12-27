/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphTransverseSphere

/-! # Weighted tangential averages of retarded fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable (d a h : Box) (t : ℝ)

def radius (t s : ℝ) := max 0 (t-max 0 s)

theorem Box.pos (f : Box) : 0 ≤ f.bound := (f.nonneg 0 0 0).trans (f.le _ _ _)

/-- The full integrand after spherical change of variables. The radius
is clamped outside the integration interval to define a global box. -/
def packet : Box where
  val s z x := d.val s z x + radius t s*(d.val s z x + a.val s z x + h.val s z x)
  bound := d.bound + max 0 t * (d.bound + a.bound + h.bound)
  nonneg s z x := add_nonneg (d.nonneg _ _ _) (mul_nonneg (le_max_left _ _)
    (add_nonneg (add_nonneg (d.nonneg _ _ _) (a.nonneg _ _ _)) (h.nonneg _ _ _)))
  le s z x := by
    have er : radius t s ≤ max 0 t :=
      max_le_max le_rfl (sub_le_self _ (le_max_left _ _))
    exact add_le_add (d.le _ _ _) (mul_le_mul er
      (add_le_add (add_le_add (d.le _ _ _) (a.le _ _ _)) (h.le _ _ _))
      (add_nonneg (add_nonneg (d.nonneg _ _ _) (a.nonneg _ _ _)) (h.nonneg _ _ _)) (le_max_left _ _))
  meas := d.meas.add ((show Measurable (fun p : ℝ × ℝ × Tangent => radius t p.1) by
    unfold radius; fun_prop).mul ((d.meas.add a.meas).add h.meas))

private theorem four {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} {x y z : ι → ℝ}
    (ix : Integrable x μ) (iy : Integrable y μ) (iz : Integrable z μ) (r : ℝ) :
    (∫ i, x i + r*(x i+y i+z i) ∂μ) =
      (∫ i, x i ∂μ) + r*((∫ i, x i ∂μ)+(∫ i, y i ∂μ)+(∫ i, z i ∂μ)) := by
  have sum : Integrable (fun i => x i+y i+z i) μ := (ix.add iy).add iz
  have pair : Integrable (fun i => x i+y i) μ := ix.add iy
  rw [integral_add ix (sum.const_mul r),integral_const_mul,integral_add pair iz,integral_add ix iy]

theorem packet_column {s : ℝ} (hs : s ∈ Ioo 0 t) (z : ℝ) :
    (packet d a h t).column s z =
      d.column s z + (t-s)*(d.column s z + a.column s z + h.column s z) := by
  rw [Box.column,col,← show (∫ x, beta x * d.val s z x) +
    (t-s)*((∫ x, beta x * d.val s z x)+(∫ x, beta x*a.val s z x)+(∫ x, beta x*h.val s z x)) =
    d.column s z + (t-s)*(d.column s z+a.column s z+h.column s z) from rfl,
    ← four (d.integ s z) (a.integ s z) (h.integ s z)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [packet,radius,max_eq_right hs.1.le,max_eq_right (sub_nonneg.mpr hs.2.le)]
  ring

theorem circle_packet {s : ℝ} (hs : s ∈ Ioo 0 t) (z : ℝ) :
    circle (packet d a h t) t z s =
      circle d t z s + (t-s)*(circle d t z s + circle a t z s + circle h t z s) := by
  have m : Measurable (fun u : ℝ => (s,z+(t-s)*u)) := by fun_prop
  simp only [circle,intervalIntegral.integral_of_le (show (-1:ℝ) ≤ 1 by norm_num),
    packet_column d a h t hs]
  exact four (d.col_integrable m) (a.col_integrable m) (h.col_integrable m) (t-s)

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
