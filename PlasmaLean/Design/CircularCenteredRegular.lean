/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularReducedStep
public import PlasmaLean.Design.CircularSmoothFourier
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # Regularity of continuous solutions of the centered multiplier equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real Set MeasureTheory

variable {τ s r μ m : ℝ} {f v : ℝ → ℝ}

private theorem irr (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0) :
    Irrational (shift τ s r / (2*π)) := by
  rintro ⟨q,hq⟩
  rw [Rat.cast_def] at hq
  have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have eq : (q.den:ℝ) * shift τ s r = q.num * (2*π) := by
    field_simp at hq
    linarith
  have e : Complex.exp (((q.den:ℝ) * shift τ s r : ℝ) * Complex.I) = 1 := by
    rw [eq]
    push_cast
    rw [mul_assoc,Complex.exp_int_mul_two_pi_mul_I]
  have d := hf.2 q.den q.den_pos
  unfold shift at e
  rw [e,sub_self,norm_zero,mul_zero] at d
  exact (not_lt_of_ge d) (by positivity)

private theorem max_per {w : ℝ → ℝ} (c : Continuous w) (p : Function.Periodic w (2*π)) :
    ∃ x, ∀ y, w y ≤ w x := by
  have hp : 0 < 2*π := by positivity
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hp.le) c.continuousOn
  refine ⟨x,?_⟩
  intro y
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hp y 0
  rw [zero_add] at hn
  rw [← p.sub_zsmul_eq (x := y) n]
  exact hx (Ico_subset_Icc_self hn)

private theorem invariant {w : ℝ → ℝ} {Ω b : ℝ} (hΩ : Irrational (Ω/(2*π))) (hm : 0 ≤ μ)
    (c : Continuous w) (p : Function.Periodic w (2*π))
    (eq : ∀ x, w (x+Ω) - μ*w x = b) : ∀ x, w x = w 0 := by
  obtain ⟨a,ha⟩ := max_per c p
  obtain ⟨d,hd⟩ := max_per c.neg (fun x => congrArg Neg.neg (p x))
  have lo (x : ℝ) : w d ≤ w x := neg_le_neg_iff.mp (hd x)
  have ea : w a - μ*w a = b := by
    have e := eq (a-Ω)
    rw [sub_add_cancel] at e
    linarith [eq a,ha (a+Ω),mul_le_mul_of_nonneg_left (ha (a-Ω)) hm]
  have ed : w d - μ*w d = b := by
    have e := eq (d-Ω)
    rw [sub_add_cancel] at e
    linarith [eq d,lo (d+Ω),mul_le_mul_of_nonneg_left (lo (d-Ω)) hm]
  by_cases h : μ = 1
  · have per : Function.Periodic w Ω := by
      intro x
      rw [h] at ea
      simpa [h,← ea,sub_eq_zero] using eq x
    let G : AddSubgroup ℝ := {
      carrier := {x | Function.Periodic w x}
      zero_mem' := by show Function.Periodic w 0; intro x; simp
      add_mem' := fun {_ _} h k => Function.Periodic.add_period h k
      neg_mem' := fun {_} h => Function.Periodic.neg h }
    have dense : Dense (AddSubgroup.closure {Ω,2*π} : Set ℝ) :=
      dense_addSubgroupClosure_pair_iff.mpr hΩ
    have sub : AddSubgroup.closure {Ω,2*π} ≤ G := by
      rw [AddSubgroup.closure_le]
      exact Set.pair_subset_iff.mpr ⟨per,p⟩
    intro x
    apply closure_minimal (t := {t | w t = w 0}) _ (isClosed_eq c continuous_const) (dense x)
    intro t ht
    have pt : Function.Periodic w t := sub ht
    simpa using pt 0
  · have z : w a = w d := sub_eq_zero.mp
      ((mul_eq_zero.mp (show (μ-1)*(w a-w d) = 0 by linarith)).resolve_left (sub_ne_zero.mpr h))
    intro x
    linarith [ha x,ha 0,lo x,lo 0]

private theorem affine {g : ℝ → ℝ} {k : ℝ} (d : ∀ x, HasDerivAt g k x) (x : ℝ) :
    g x = g 0 + x*k := by
  have h (t : ℝ) : HasDerivAt (fun t => g t - t*k) 0 t := by
    simpa [Pi.sub_def] using (d t).sub ((hasDerivAt_id' t).mul_const k)
  have eq := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) x 0
  linarith

private theorem primitive {w : ℝ → ℝ} (c : Continuous w) (p : Function.Periodic w (2*π)) :
    ∃ (u : ℝ → ℝ) (a : ℝ), Function.Periodic u (2*π) ∧
      ∀ t, HasDerivAt u (w t - a) t := by
  let g := fun x => ∫ t in (0:ℝ)..x, w t
  have dg (x : ℝ) : HasDerivAt g (w x) x :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  let a := (g (2*π)-g 0)/(2*π)
  let u := fun x => g x - x*a
  have du (x : ℝ) : HasDerivAt u (w x - a) x := by
    simpa only [one_mul,Pi.sub_def,u] using (dg x).sub ((hasDerivAt_id' x).mul_const a)
  refine ⟨u,a,?_,du⟩
  have d (x : ℝ) : HasDerivAt (fun x => u (x+2*π)-u x) 0 x := by
    simpa only [p x,sub_self,Pi.sub_def] using
      ((du (x+2*π)).comp_add_const x (2*π)).sub (du x)
  have h : u (2*π) = u 0 := by unfold u a; field_simp; ring
  intro x
  simpa only [zero_add,h,sub_self,mul_zero,add_zero,sub_eq_zero] using affine d x

private theorem lift {w : ℝ → ℝ} {b Ω : ℝ}
    (h : Centered s Ω μ m f v) (hw : Centered s Ω μ b (deriv f) w)
    (hΩ : Irrational (Ω/(2*π))) (hm : 0 ≤ μ) (df : Differentiable ℝ f) :
    ∃ a : ℝ, ∀ x, HasDerivAt v (w x - a) x := by
  obtain ⟨u,a,pu,du⟩ := primitive hw.1 hw.2.1
  let G := fun x => u (x+Ω) - μ*u x - s^2*f x
  let k := -s^2*b - a + μ*a
  have dg (x : ℝ) : HasDerivAt G k x := by
    have d := (((du (x+Ω)).comp_add_const x Ω).sub ((du x).const_mul μ)).sub
      ((df x).hasDerivAt.const_mul (s^2))
    have eq : w (x+Ω)-a-μ*(w x-a)-s^2*deriv f x = k := by
      unfold k
      linarith [hw.2.2 x]
    rw [eq] at d
    exact d
  have pg : G (2*π) = G 0 := by
    have eq := h.2.2 (2*π)
    rw [add_comm (2*π),h.2.1 Ω,show v (2*π) = v 0 by simpa using h.2.1 0] at eq
    have pf : s^2*f (2*π) = s^2*f 0 := by
      have d := h.2.2 0
      rw [zero_add] at d
      linarith
    unfold G
    rw [add_comm (2*π),pu Ω,show u (2*π) = u 0 by simpa using pu 0,pf,zero_add]
  have hk : k = 0 := by
    have he := affine dg (2*π)
    exact (mul_eq_zero.mp (show 2*π*k = 0 by linarith)).resolve_left (by positivity)
  have eq (x : ℝ) : G x = G 0 := by rw [affine dg x,hk,mul_zero,add_zero]
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (du x).continuousAt
  have he := invariant (w := fun x => v x-u x) (b := -s^2*m-G 0) hΩ hm (h.1.sub cu)
    (fun x => by dsimp only; rw [h.2.1 x,pu x]) (fun x => by
      have e := eq x
      unfold G at e ⊢
      linarith [h.2.2 x])
  have ev : v = fun x => u x + (v 0-u 0) := by
    funext x
    exact sub_eq_iff_eq_add'.mp (he x)
  exact ⟨a,fun x => by rw [ev]; exact (du x).add_const _⟩

/-- Solving the differentiated equation determines the derivative of
the original solution up to an additive constant. -/
theorem Centered.lift_deriv {w : ℝ → ℝ} {b : ℝ}
    (h : Centered s (shift τ s r) μ m f v)
    (hw : Centered s (shift τ s r) μ b (deriv f) w)
    (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (hμ : 1/4 ≤ μ) (df : Differentiable ℝ f) :
    ∃ a : ℝ, ∀ x, HasDerivAt v (w x - a) x :=
  lift h hw (irr hf ht hs) (by linarith) df

theorem Centered.forcing_periodic {Ω : ℝ} (h : Centered s Ω μ m f v) (hs : s ≠ 0) :
    Function.Periodic f (2*π) := by
  intro x
  have eq := h.2.2 (x+2*π)
  rw [show x+2*π+Ω = x+Ω+2*π by ring,h.2.1 (x+Ω),h.2.1 x] at eq
  exact sub_left_injective (b := m)
    (mul_left_cancel₀ (pow_ne_zero 2 hs) (eq.symm.trans (h.2.2 x)))

/-- A solution gains one derivative by integrating the solution for the
differentiated forcing. Only the final differentiated equation needs the
three spare derivatives for absolute Fourier summation. -/
theorem Centered.regular_order (h : Centered s (shift τ s r) μ m f v)
    (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0) (hμ : 1/4 ≤ μ)
    (k : ℕ) (cf : ContDiff ℝ (↑(k+3 : ℕ)) f) : ContDiff ℝ k v := by
  induction k generalizing m f v with
  | zero => simpa using h.1
  | succ k ih =>
    rw [show k.succ + 3 = (k+3)+1 by omega,Nat.cast_add,Nat.cast_one] at cf
    have cd : ContDiff ℝ (↑(k+3 : ℕ)) (deriv f) := cf.deriv'
    have cd3 : ContDiff ℝ 3 (deriv f) :=
      cd.of_le (by exact_mod_cast (show 3 ≤ k+3 by omega))
    have pd : Function.Periodic (deriv f) (2*π) := by
      intro x
      rw [← deriv_comp_add_const,show (fun t => f (t+2*π)) = f from funext (h.forcing_periodic hs)]
    obtain ⟨b,data⟩ := smooth_fourier τ cd3 pd
    obtain ⟨w,cw,pw,ew⟩ := data.solve hf ht hs hμ
    have hw : Centered s (shift τ s r) μ b (deriv f) w := ⟨cw,pw,ew⟩
    have sw := ih hw cd
    obtain ⟨a,da⟩ := h.lift_deriv hw hf ht hs hμ (cf.differentiable (by simp))
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (da x).differentiableAt,by simp,?_⟩
    rw [show deriv v = fun x => w x - a from funext fun x => (da x).deriv]
    exact sw.sub contDiff_const

/-- Six derivatives of the forcing give three for every continuous solution. -/
theorem Centered.regular (h : Centered s (shift τ s r) μ m f v)
    (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0) (hμ : 1/4 ≤ μ)
    (cf : ContDiff ℝ 6 f) : ContDiff ℝ 3 v := by
  simpa using h.regular_order hf ht hs hμ 3 (by simpa using cf)

end PlasmaLean.Circular.Construction.Flow.CircleEquation
