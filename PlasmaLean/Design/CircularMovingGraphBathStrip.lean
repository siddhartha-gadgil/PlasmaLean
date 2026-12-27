/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphEntropyFlux

/-! # Absorbing kinetic exit and entropy estimates on a growing domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Real Filter

/-- All quantities are divided by the cube of the linear dilation.
The outgoing energy is weighted by half the inverse bath temperature. -/
structure Account where
  number : ℝ
  heat : ℝ
  relative : ℝ
  field : ℝ
  fisher : ℝ
  pn : 0 ≤ number
  ph : 0 ≤ heat
  pr : 0 ≤ relative
  pf : 0 ≤ field
  pd : 0 ≤ fisher

def Account.cost (b : Account) := b.heat + b.relative + b.field + b.fisher

/-- A continuity test supported off a relative boundary layer of thickness α.
The second inequality comes from integrated current dissipation. -/
def Strip (b : Account) (L C : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ R : ℝ, b.number ≤ C*α + R ∧
    R^2 ≤ C*b.fisher / (α^2*L)

/-- Testing the outgoing entropy with the energy weight minus a constant. -/
def Boundary (b : Account) (C : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → b.cost ≤ a*b.number + Real.exp (-a)*C

variable {b : Account} {C L r : ℝ}

theorem Boundary.coarse (h : Boundary b C) : b.fisher ≤ C := by
  have a := h 0 le_rfl
  simp only [Account.cost,neg_zero,exp_zero,one_mul,zero_mul,zero_add] at a
  linarith only [a,b.ph,b.pr,b.pf]

theorem strip_number (pc : 0 ≤ C) (pr : 0 < r) (small : r ≤ 1)
    (large : (r^4)⁻¹ ≤ L) (strip : Strip b L C) (h : Boundary b C) :
    b.number ≤ 2*C*r := by
  have pl : 0 < L := lt_of_lt_of_le (by positivity) large
  obtain ⟨R,a,d⟩ := strip r pr small
  have z : 1 ≤ r^4 * L := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < r^4)).mp large
  have k : R^2 ≤ (C*r)^2 := by
    refine d.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    calc
      _ ≤ C*C := mul_le_mul_of_nonneg_left h.coarse pc
      _ ≤ C*C*(r^4*L) := le_mul_of_one_le_right (by positivity) z
      _ = _ := by ring
  nlinarith only [a,k,mul_nonneg pc pr.le,sq_nonneg (R-C*r)]

theorem strip_cost (pc : 0 ≤ C) (pr : 0 < r) (small : r ≤ 1)
    (large : (r^4)⁻¹ ≤ L) (strip : Strip b L C) (h : Boundary b C) :
    b.cost ≤ C*r*(1-2*Real.log r) := by
  have z := neg_nonneg.mpr (Real.log_nonpos pr.le small)
  have a := h _ z
  rw [neg_neg,Real.exp_log pr] at a
  linarith only [a,mul_le_mul_of_nonneg_left (strip_number pc pr small large strip h) z]

/-- A convenient log-free version with a single small parameter. -/
theorem strip_small (pc : 0 ≤ C) (pr : 0 < r) (small : r ≤ 1)
    (large : (r^8)⁻¹ ≤ L) (strip : Strip b L C) (h : Boundary b C) :
    b.number ≤ 2*C*r^2 ∧ b.cost ≤ 3*C*r := by
  rw [show (8 : ℕ) = 2*4 by norm_num, pow_mul] at large
  have sm : r^2 ≤ 1 := by nlinarith
  refine ⟨strip_number pc (by positivity) sm large strip h,?_⟩
  have k := h r⁻¹ (by positivity)
  have e : Real.exp (-r⁻¹) ≤ r := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) pr]
    linarith only [Real.add_one_le_exp r⁻¹]
  calc
    _ ≤ r⁻¹ * (2*C*r^2) + r*C := k.trans (add_le_add
      (mul_le_mul_of_nonneg_left (strip_number pc (by positivity) sm large strip h)
        (by positivity)) (mul_le_mul_of_nonneg_right e pc))
    _ = _ := by field_simp; ring

open MeasureTheory

/-- The flux measure includes division by the reference volume factor L³.
The bulk free energy inequality and the electrostatic work identity are
separate inputs, sharing the same work. -/
theorem boundary_of_work {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f m w : X → ℝ} {work : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 < m x)
    (he : Integrable (fun x => entropy (f x) (m x) - m x) μ)
    (hw : Integrable (fun x => w x * f x) μ) (hi : Integrable f μ)
    (hb : Integrable (fun x => Real.exp (w x) * m x) μ)
    (particles : b.number = ∫ x, f x ∂μ)
    (heat : b.heat = ∫ x, w x * f x ∂μ)
    (hot : (∫ x, Real.exp (w x) * m x ∂μ) ≤ C)
    (kinetic : b.relative + b.fisher + (∫ x, entropy (f x) (m x) - m x ∂μ) ≤ work)
    (electric : b.field = -work) : Boundary b C := by
  intro a _
  have z := flux hf hm he hw hi hb a
  unfold Account.cost
  rw [particles,heat,electric]
  linarith only [z,kinetic,mul_le_mul_of_nonneg_left hot (Real.exp_pos (-a)).le]

/-- Feeding dissipation back into the estimate reduces the required dilation. -/
theorem bootstrap {a : ℝ} (pc : 0 ≤ C) (pr : 0 < r) (small : r ≤ 1)
    (pa : 1 ≤ a) (tail : Real.exp (-a) ≤ r) (large : a / r^3 ≤ L)
    (strip : Strip b L C) (h : Boundary b C) :
    b.number ≤ 3*C*r ∧ b.cost ≤ 4*C*a*r := by
  have pos : 0 < a := by linarith
  have pl : 0 < L := lt_of_lt_of_le (by positivity) large
  obtain ⟨R,n,k⟩ := strip r pr small
  have d : b.cost ≤ a*b.number + r*C :=
    (h a pos.le).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right tail pc))
  have f : b.fisher ≤ a*(C*r + R + C*r) := by
    unfold Account.cost at d
    linarith only [d,b.ph,b.pr,b.pf,mul_le_mul_of_nonneg_left n pos.le,
      mul_le_mul_of_nonneg_right pa (mul_nonneg pc pr.le)]
  have s : R^2 ≤ C*r*(C*r+R+C*r) := by
    have e := (div_le_iff₀ (by positivity : 0 < r^3)).mp large
    have t := (le_div_iff₀ (by positivity : 0 < r^2*L)).mp k
    apply le_of_mul_le_mul_left _ pos
    linarith only [mul_le_mul_of_nonneg_left f (mul_nonneg pc pr.le),
      mul_le_mul_of_nonneg_left e (sq_nonneg R),mul_le_mul_of_nonneg_right t pr.le]
  have u : R ≤ 2*(C*r) := by
    by_contra! z
    have w : 0 < R+C*r := by linarith [mul_nonneg pc pr.le]
    linarith only [s,mul_pos (sub_pos.mpr z) w]
  have nn : b.number ≤ 3*C*r := by linarith
  exact ⟨nn,by linarith only [d,mul_le_mul_of_nonneg_left nn pos.le,
    mul_le_mul_of_nonneg_right pa (mul_nonneg pc pr.le)]⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
