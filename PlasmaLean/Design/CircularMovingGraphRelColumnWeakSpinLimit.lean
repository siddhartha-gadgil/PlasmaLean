/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakSpinJoint

/-! # The full angular commutator tends to zero on every compact annulus -/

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
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace WeakSpin

open Translate

variable {T a δ η R : ℝ} {K : Set Y} {j : Fin 3}
    {F : ℝ → Y → ℝ} {G : ℝ × Y → ℝ}

theorem Rep.transformed (w : Rep T (cthickening η K) j F G) (f : Confined T F)
    (l : ∀ t, LocallyIntegrable (F t) volume) (k : IsCompact K)
    (s : ∀ x ∈ K, ‖x.2‖ ∈ Icc (2*η) R)
    (α : ℝ) (pa : 0 < a) (ha : a ≤ 1) (d : δ ∈ Ioo 0 η) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂volume.restrict K,
      remainder F α (a*δ) δ j t x = transform G α a δ j (t,x) := by
  have p := mul_pos pa d.1
  have m := (confined f l α p d.1 j).meas
  apply (Measure.ae_ae_comm (p:=fun t x => remainder F α (a*δ) δ j t x =
    transform G α a δ j (t,x)) (measurableSet_eq_fun m (transform_meas w.meas α a δ j))).mpr
  filter_upwards [ae_restrict_mem k.measurableSet] with x hx
  have h : closedBall x (max (a*δ) δ) ⊆ cthickening η K :=
    (closedBall_subset_closedBall (max_le (mul_le_of_le_one_left d.1.le ha) le_rfl
      |>.trans d.2.le)).trans (closedBall_subset_cthickening hx η)
  filter_upwards [w.commute l α p d.1 h,w.slices] with t e g
  exact e.trans (spin_actual g.locallyIntegrable α pa ha d.1 j x
    (by linarith [d.2,(s x hx).1]) t)

theorem Rep.limit (w : Rep T (cthickening η K) j F G) (f : Confined T F)
    (l : ∀ t, LocallyIntegrable (F t) volume) (k : IsCompact K) (p : 0 < η)
    (s : ∀ x ∈ K, ‖x.2‖ ∈ Icc (2*η) R) (α : ℝ) (pa : 0 < a) (ha : a ≤ 1) :
    Tendsto (fun δ => ∫ t in Ioc 0 T, ∫ x in K,
      |remainder F α (a*δ) δ j t x|^2) (𝓝[>] 0) (𝓝 0) := by
  let A := Icc (0:ℝ) T ×ˢ K
  have u : IsCompact A := isCompact_Icc.prod k
  have v : ∀ z ∈ A, ‖z.2.2‖ ∈ Icc (2*η) R := fun _ h => s _ h.2
  apply (angular_cube u.measurableSet w.meas p (w.square.restrict _) pa ha α v j).product.congr'
  filter_upwards [Ioo_mem_nhdsGT p] with δ d
  rw [integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [w.transformed f l k s α pa ha d] with t ht
  apply integral_congr_ae
  filter_upwards [ht] with y hy
  rw [hy]
  rfl

end WeakSpin

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
