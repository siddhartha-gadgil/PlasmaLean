/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothWork
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

open scoped BoundedContinuousFunction
abbrev FieldInput (S : ℝ) := C(Window S, Space →ᵇ Fiber)
abbrev Currents (S : ℝ) := C(Window S, Current)

namespace Kernel
variable (k : Kernel) {S : ℝ}

def field (u : State) : Space →ᵇ Fiber :=
  BoundedContinuousFunction.ofNormedAddCommGroup (k.observe u)
    (k.observe_joint.comp₂ continuous_id continuous_const) _ (k.observe_bound u)

theorem field_cont : Continuous k.field := by
  refine LipschitzWith.continuous (K:=k.size.toNNReal) (LipschitzWith.of_dist_le_mul ?_)
  intro u v
  rw [dist_eq_norm,dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro y
  change ‖k.observe u y - k.observe v y‖ ≤ _
  have h : k.observe (u-v) y = k.observe u y - k.observe v y := by
    unfold observe
    rw [← integral_sub (k.observe_int u y) (k.observe_int v y)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with x e
    rw [e,Pi.sub_apply,smul_sub]
  rw [← h]
  exact (k.observe_bound _ _).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

def observePath (x : History S) : FieldInput S :=
  ContinuousMap.comp ⟨k.field,k.field_cont⟩ x

def drive (J : Currents S) : History S :=
  ContinuousMap.comp ⟨fun j => -k.source j,k.source_cont.neg⟩ J

theorem coupled (p : 0 ≤ S) (u : State) (A : FieldInput S → Currents S)
    (ca : ∀ t : Window S, ∀ x y : FieldInput S,
      (∀ s : Window S, s.val ≤ t.val → x s = y s) → A x t = A y t)
    (c : Continuous A) {K : Set Space} (cp : IsCompact K) {M : ℝ} (m : 0 < M)
    (ran : ∀ x t, ‖A x t‖ ≤ M ∧ ∀ᵐ y, y ∉ K → A x t y = 0) :
    ∃ x : History S, ∀ t : Window S,
      x t = forced u (extend p (k.drive (A (k.observePath x)))) t.val := by
  obtain ⟨T,b,h⟩ := k.source_compact cp m
  refine feedback p u (A:=k.drive ∘ A ∘ k.observePath) ?_ ?_ (b.image continuous_neg) ?_
  · intro t x y e
    have j := ca t (k.observePath x) (k.observePath y) (fun s hs => congrArg k.field (e s hs))
    exact congrArg (fun z => -k.source z) j
  · exact (ContinuousMap.continuous_postcomp ⟨_,k.source_cont.neg⟩).comp
      (c.comp (ContinuousMap.continuous_postcomp ⟨_,k.field_cont⟩))
  · intro x t
    exact ⟨_,h _ (ran _ _).1 (ran _ _).2,rfl⟩

theorem coupled_work (p : 0 ≤ S) (u : State) (J : Currents S) (x : History S)
    (e : ∀ t : Window S, x t = forced u (extend p (k.drive J)) t.val) (t : Window S) :
    ‖x t‖^2 - ‖u‖^2 = -(∫ s in (0:ℝ)..t.val, 2 * (∫ y,
      inner ℂ (k.observePath x (projIcc 0 S p s) y) (J (projIcc 0 S p s) y)).re) := by
  rw [e t,energy_int u ((extend_cont p (k.drive J)).intervalIntegrable _ _),
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  let r : Window S := ⟨s,hs.1,hs.2.trans t.property.2⟩
  dsimp only
  rw [show projIcc 0 S p s = r from projIcc_val p r]
  change 2 * (inner ℂ (forced u (extend p (k.drive J)) r.val)
    (extend p (k.drive J) r.val)).re = -(2 * (∫ y, inner ℂ (k.observe (x r) y) (J r y)).re)
  rw [← e,extend_val,← k.work]
  change 2 * (inner ℂ (x r) (-k.source (J r))).re = _
  rw [inner_neg_right,Complex.neg_re,mul_neg]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
