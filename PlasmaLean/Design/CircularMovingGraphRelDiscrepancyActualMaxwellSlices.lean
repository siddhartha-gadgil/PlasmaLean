/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellMoving

/-! # Differentiating spatial Maxwell slices in the energy norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {v w : ℝ → MaxwellGroup.State} {b d : ℝ × Space → MaxwellGroup.Fiber}

def Realizes (v : ℝ → MaxwellGroup.State) (b : ℝ × Space → MaxwellGroup.Fiber) : Prop :=
  ∀ t, ∀ᵐ x, v t x = b (t,x)

theorem slices {X : Type} [TopologicalSpace X] [Zero X] {a : ℝ × Space → X}
    (k : HasCompactSupport a) (t : ℝ) : HasCompactSupport (fun x => a (t,x)) :=
  HasCompactSupport.intro (k.image continuous_snd) fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ⟨(t,x),h,rfl⟩

theorem realize (c : Continuous b) (k : HasCompactSupport b) :
    ∃ v, Realizes v b := by
  have m (t : ℝ) : MemLp (fun x => b (t,x)) 2 volume :=
    (c.comp₂ continuous_const continuous_id).memLp_of_hasCompactSupport (slices k t)
  exact ⟨fun t => (m t).toLp _,fun t => (m t).coeFn_toLp⟩

private theorem budget (c : Continuous b) (k : HasCompactSupport b) :
    ∃ C : Space → ℝ, Integrable (fun x => (C x + C x)^2) ∧
      ∀ x t, ‖b (t,x)‖ ≤ C x := by
  obtain ⟨A,h⟩ := k.exists_bound_of_continuous c
  let K := Prod.snd '' tsupport b
  have ck : IsCompact K := k.image continuous_snd
  let C := K.indicator fun _ => A
  refine ⟨C,?_,?_⟩
  · have e : (fun x => (C x + C x)^2) = K.indicator (fun _ => (A+A)^2) := by
      funext x
      by_cases p : x ∈ K <;> simp [C,p]
    rw [e,integrable_indicator_iff ck.measurableSet]
    exact integrableOn_const ck.measure_lt_top.ne
  · intro x t
    by_cases p : x ∈ K
    · rw [show C x = A from indicator_of_mem p _]
      exact h _
    · have z : b (t,x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun a => p ⟨(t,x),a,rfl⟩
      simp [C,p,z]

private theorem diff_sq {C : ℝ} {p q : MaxwellGroup.Fiber} (a : ‖p‖ ≤ C) (b : ‖q‖ ≤ C) :
    ‖p-q‖^2 ≤ (C+C)^2 :=
  pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add a b)) _

theorem Realizes.cont (e : Realizes v b) (c : Continuous b) (k : HasCompactSupport b) :
    Continuous v := by
  obtain ⟨C,i,h⟩ := budget c k
  refine continuous_iff_continuousAt.mpr fun t => l2lim (f := fun s x => b (s,x))
    (Eventually.of_forall e) ?_ i ?_
  · filter_upwards [e t] with x ex
    rw [ex]
    exact (c.comp₂ continuous_id continuous_const).tendsto t
  · filter_upwards with s
    filter_upwards [e t] with x ex
    rw [ex]
    exact diff_sq (h x s) (h x t)

private theorem slope_bd (j : ∀ t x, HasDerivAt (fun s => b (s,x)) (d (t,x)) t)
    (x : Space) {C : ℝ} (a : ∀ t, ‖d (t,x)‖ ≤ C) (t : ℝ) {h : ℝ} (ph : h ≠ 0) :
    ‖h⁻¹ • (b (t+h,x) - b (t,x))‖ ≤ C := by
  have z := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (j s x).hasDerivWithinAt) (fun s _ => a s) (mem_univ t) (mem_univ (t+h))
  rw [add_sub_cancel_left] at z
  rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ph),mul_comm]
  exact z

theorem Realizes.derivative (e : Realizes v b) (f : Realizes w d)
    (c : Continuous d) (k : HasCompactSupport d)
    (j : ∀ t x, HasDerivAt (fun s => b (s,x)) (d (t,x)) t) (t : ℝ) :
    HasDerivAt v (w t) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  obtain ⟨C,i,h⟩ := budget c k
  refine l2lim (f := fun u x => u⁻¹ • (b (t+u,x) - b (t,x))) ?_ ?_ i ?_
  · filter_upwards with u
    filter_upwards [Lp.coeFn_smul u⁻¹ (v (t+u)-v t),Lp.coeFn_sub (v (t+u)) (v t),
      e (t+u),e t] with x a l m n
    rw [a,Pi.smul_apply,l,Pi.sub_apply,m,n]
  · filter_upwards [f t] with x a
    rw [a]
    have y := j t x
    rw [hasDerivAt_iff_tendsto_slope_zero] at y
    exact y
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [f t] with x a
    rw [a]
    exact diff_sq (slope_bd j x (h x) t hu) (h x t)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
