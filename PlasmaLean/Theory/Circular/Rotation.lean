/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.LinearCombination

/-!
# Circular axis with rotating quadrupole

The input is the flux-normalized variational equation of the circular axis,
in the phase convention of the fast-rotation note. The formula for the
action variation is treated as a separate functional, without assuming
a field realization or differentiability of moving turning points.
-/
@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Rotation
open Real

/-- First component in the frame rotating at speed n. -/
def u (n a w x y t : ℝ) := cos (w*t)*x + sin (w*t)*((a+n)*y/w)

/-- Second component in the rotating frame. -/
def v (n a w x y t : ℝ) := cos (w*t)*y + sin (w*t)*((a-n)*x/w)

/-- Lab-frame first component. -/
def X (n a w x y t : ℝ) := cos (n*t)*u n a w x y t - sin (n*t)*v n a w x y t

/-- Lab-frame second component. -/
def Y (n a w x y t : ℝ) := sin (n*t)*u n a w x y t + cos (n*t)*v n a w x y t

variable {n a w : ℝ}

/-- The rotating-frame generator has off-diagonal entries a+n and a−n. -/
theorem rotating (hw : w ≠ 0) (freq : w^2 = n^2 - a^2) (x y t : ℝ) :
    HasDerivAt (u n a w x y) ((a+n)*v n a w x y t) t ∧
    HasDerivAt (v n a w x y) ((a-n)*u n a w x y t) t := by
  have d := (hasDerivAt_id' t).const_mul w
  constructor
  · convert (d.cos.mul_const x).add (d.sin.mul_const ((a+n)*y/w)) using 1
    · rfl
    unfold v
    field_simp
    ring_nf
    rw [freq]
    ring
  · convert (d.cos.mul_const y).add (d.sin.mul_const ((a-n)*x/w)) using 1
    · rfl
    unfold u
    field_simp
    ring_nf
    rw [freq]
    ring

/-- The initial data are recovered exactly. -/
theorem initial (n a w x y : ℝ) :
    X n a w x y 0 = x ∧ Y n a w x y 0 = y := by
  simp [X, Y, u, v]

/-- Multiplication by the rotated symmetric traceless quadrupole, written
in terms of its two projections on the moving axes. -/
theorem fundamental (hw : w ≠ 0) (freq : w^2 = n^2 - a^2) (x y t : ℝ) :
    let c := cos (n*t)
    let s := sin (n*t)
    let p := c*X n a w x y t + s*Y n a w x y t
    let q := c*Y n a w x y t - s*X n a w x y t
    HasDerivAt (X n a w x y) (a*(c*q-s*p)) t ∧
    HasDerivAt (Y n a w x y) (a*(s*q+c*p)) t := by
  dsimp only
  have h := sin_sq_add_cos_sq (n*t)
  have p : cos (n*t)*X n a w x y t + sin (n*t)*Y n a w x y t = u n a w x y t := by
    unfold X Y
    linear_combination u n a w x y t * h
  have q : cos (n*t)*Y n a w x y t - sin (n*t)*X n a w x y t = v n a w x y t := by
    unfold X Y
    linear_combination v n a w x y t * h
  rw [p,q]
  obtain ⟨du,dv⟩ := rotating hw freq x y t
  have d := (hasDerivAt_id' t).const_mul n
  constructor
  · convert (d.cos.mul du).sub (d.sin.mul dv) using 1
    · rfl
    ring
  · convert (d.sin.mul du).add (d.cos.mul dv) using 1
    · rfl
    ring


/-- Low-frequency example of the note. -/
def omega : ℝ := √11 / 2

/-- The square is exactly the required frequency difference. -/
theorem omega_sq : omega^2 = (3:ℝ)^2 - (5/2:ℝ)^2 := by
  unfold omega
  rw [div_pow, sq_sqrt (by norm_num)]
  norm_num

/-- No rational relation with the toroidal angle. -/
theorem irrational_omega : Irrational omega := by
  have h : Irrational (√11) := by
    rw [irrational_sqrt_ofNat_iff]
    rintro ⟨m, hm⟩
    have : m ≤ 3 ∨ 4 ≤ m := by omega
    rcases this with h | h <;> nlinarith
  simpa [omega] using h.div_natCast (show (2:ℕ) ≠ 0 by norm_num)

/-- The low-frequency solution has no nonzero initial vector fixed
after any positive number of turns. -/
theorem no_resonance {k : ℕ} (hk : k ≠ 0) {x y : ℝ}
    (hx : X 3 (5/2) omega x y (k*(2*π)) = x)
    (hy : Y 3 (5/2) omega x y (k*(2*π)) = y) : x = 0 ∧ y = 0 := by
  have c : cos (3*(k*(2*π))) = 1 := by
    convert cos_nat_mul_two_pi (3*k) using 2
    push_cast
    ring
  have s : sin (3*(k*(2*π))) = 0 := by
    nlinarith [sin_sq_add_cos_sq (3*(k*(2*π)))]
  simp only [X, Y, c, s, one_mul, zero_mul, sub_zero, zero_add, u, v] at hx hy
  let t := omega * (k*(2*π))
  have nc : cos t ≠ 1 := by
    intro h
    obtain ⟨j,hj⟩ := (cos_eq_one_iff t).mp h
    apply (irrational_omega.mul_natCast hk).ne_int j
    apply mul_right_cancel₀ (show (2*π:ℝ) ≠ 0 by positivity)
    rw [hj]
    unfold t
    ring
  have hw : omega ≠ 0 := by unfold omega; positivity
  have q : sin t * ((5/2+3)/omega) * (sin t * ((5/2-3)/omega)) = -(sin t)^2 := by
    field_simp
    nlinarith [congrArg (fun a : ℝ => sin t ^ 2 * a) omega_sq]
  let p := sin t * ((5/2+3)/omega)
  let r := sin t * ((5/2-3)/omega)
  have dx : (cos t - 1)*x + p*y = 0 := by
    unfold p t
    linear_combination hx
  have dy : r*x + (cos t - 1)*y = 0 := by
    unfold r t
    linear_combination hy
  have det : (cos t - 1)^2 - p*r ≠ 0 := by
    change p*r = _ at q
    rw [q]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr nc), sq_nonneg (sin t)]
  constructor
  · apply (mul_eq_zero.mp (show ((cos t - 1)^2 - p*r)*x = 0 by
      linear_combination (cos t - 1)*dx - p*dy)).resolve_left det
  · apply (mul_eq_zero.mp (show ((cos t - 1)^2 - p*r)*y = 0 by
      linear_combination (cos t - 1)*dy - r*dx)).resolve_left det

/-- First radial response of a horizontal launch, decomposed into
the sum and difference frequencies. -/
theorem horizontal (n a w t : ℝ) :
    X n a w 1 0 t =
      ((1+(n-a)/w)*cos ((n-w)*t) + (1-(n-a)/w)*cos ((n+w)*t))/2 := by
  rw [sub_mul, add_mul n w, cos_sub, cos_add]
  unfold X u v
  ring

/-- Angular weight in the flux-normalized single-pass action variation. -/
def weight (β θ t : ℝ) : ℝ :=
  let b := β - cos t
  let h := β - cos θ
  (2*h - b) / (2*√b*√(h - b))

/-- The directional first-variation integral from the circular-axis calculation. -/
def response (n a w β θ x y : ℝ) : ℝ :=
  ∫ t in -θ..θ, weight β θ t * X n a w x y t

/-- The vertical response vanishes by parity at all angles. -/
theorem vertical (n a w β θ : ℝ) :
    response n a w β θ 0 1 = 0 := by
  let f := fun t => weight β θ t * X n a w 0 1 t
  have h : (fun t => f (-t)) = -f := by
    funext t
    simp only [f, Pi.neg_apply, weight, X, u, v, mul_neg, cos_neg, sin_neg]
    ring
  have hh := intervalIntegral.integral_comp_neg (a := -θ) (b := θ) f
  rw [h, neg_neg] at hh
  change (∫ t in -θ..θ, -f t) = _ at hh
  rw [intervalIntegral.integral_neg] at hh
  change (∫ t in -θ..θ, f t) = 0
  linarith

/-- A sign bracket for the horizontal component suffices for cancellation
of both components. Continuity across varying mirror angles is explicit. -/
theorem cancellation {β l r : ℝ} (hlr : l ≤ r)
    (h : ContinuousOn (fun t => response n a w β t 1 0) (Set.Icc l r))
    (hl : 0 < response n a w β l 1 0) (hr : response n a w β r 1 0 < 0) :
    ∃ θ ∈ Set.Ioo l r, response n a w β θ 1 0 = 0 ∧ response n a w β θ 0 1 = 0 := by
  obtain ⟨θ, ht, he⟩ := intermediate_value_Icc' hlr h
    (show (0:ℝ) ∈ Set.Icc (response n a w β r 1 0) (response n a w β l 1 0) from
      ⟨hr.le,hl.le⟩)
  refine ⟨θ, ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩, he, vertical ..⟩
  · rintro rfl
    exact hl.ne he.symm
  · rintro rfl
    exact hr.ne he


/-- The fundamental matrix has unit determinant at every angle. -/
theorem determinant (hw : w ≠ 0) (freq : w^2 = n^2 - a^2) (t : ℝ) :
    X n a w 1 0 t * Y n a w 0 1 t - X n a w 0 1 t * Y n a w 1 0 t = 1 := by
  have hr : u n a w 1 0 t * v n a w 0 1 t - u n a w 0 1 t * v n a w 1 0 t = 1 := by
    unfold u v
    field_simp
    linear_combination w^2 * sin_sq_add_cos_sq (w*t) - sin (w*t)^2 * freq
  unfold X Y
  linear_combination hr + (u n a w 1 0 t * v n a w 0 1 t - u n a w 0 1 t * v n a w 1 0 t)
    * sin_sq_add_cos_sq (n*t)

/-- Sign change of the horizontal projection from the floor to the
peak. This concerns the integrand's oscillatory factor, before weighting. -/
theorem opposite_signs :
    0 < X 3 (5/2) omega 1 0 0 ∧ X 3 (5/2) omega 1 0 π < 0 := by
  constructor
  · rw [(initial ..).1]
    norm_num
  have h1 : 3/2 < omega := by
    unfold omega
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 11 by norm_num), sqrt_nonneg 11]
  have h2 : omega < 5/2 := by
    unfold omega
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 11 by norm_num)]
  have hc : 0 < cos (omega*π) := by
    rw [← cos_sub_two_pi]
    apply cos_pos_of_mem_Ioo
    constructor
    · linarith [mul_lt_mul_of_pos_right h1 pi_pos]
    · linarith [mul_lt_mul_of_pos_right h2 pi_pos]
  unfold X u
  rw [show 3*π = π + 2*π by ring, cos_add_two_pi, sin_add_two_pi]
  simpa using hc


/-- The anisotropic rotating-frame dynamics are conjugate to a clockwise
rotation by a diagonal change of coordinates. -/
theorem scaled_rotation (hw : w ≠ 0) (freq : w^2 = n^2 - a^2)
    (hs : n+a ≠ 0) (x y t : ℝ) :
    u n a w x (w/(n+a)*y) t = cos (w*t)*x + sin (w*t)*y ∧
    v n a w x (w/(n+a)*y) t = w/(n+a) * (-sin (w*t)*x + cos (w*t)*y) := by
  have hs' : a+n ≠ 0 := by rwa [add_comm]
  constructor
  · unfold u
    field_simp
    ring
  · unfold v
    rw [show (a-n)*x/w = -(w/(n+a))*x by
      field_simp
      linear_combination x * freq]
    ring

/-- The two frequencies used to split the horizontal variation have
the advertised coefficient ratio for any admissible quadrupole. -/
theorem sideband_ratio (hw : 0 < w) (freq : w^2 = n^2 - a^2)
    (ha : 0 < a) (hn : a < n) :
    (1-(n-a)/w) / (1+(n-a)/w) = √((n-w)/(n+w)) := by
  have hn' : 0 < n := ha.trans hn
  have hp : 0 < n+w := by positivity
  have hq : 0 < n-a := by linarith
  have hden : 0 < 1+(n-a)/w := by positivity
  have he : (1-(n-a)/w) / (1+(n-a)/w) = a/(n+w) := by
    field_simp
    linear_combination freq
  rw [he]
  have hh : (a/(n+w))^2 = (n-w)/(n+w) := by
    field_simp
    linear_combination freq
  rw [← hh, sqrt_sq (by positivity)]



open Set MeasureTheory

/-- A universal singular lower bound valid inside each half-well. -/
theorem weight_lower {t θ : ℝ} (ht : 0 ≤ t) (htθ : t < θ) (hθ : θ < π) :
    (4*(π-t))⁻¹ ≤ weight 2 θ t := by
  have htπ := htθ.trans hθ
  have hcos := strictAntiOn_cos ⟨ht,htπ.le⟩ ⟨ht.trans htθ.le,hθ.le⟩ htθ
  have hs : 0 < 2 - cos t := by linarith [cos_le_one t]
  have hd : 0 < 2 - cos θ - (2 - cos t) := by linarith
  have he : √(2 - cos θ - (2 - cos t)) ≤ π-t := by
    apply sqrt_le_iff.mpr
    refine ⟨by linarith,?_⟩
    have hh := sq_le_sq.mpr (abs_sin_le_abs (x := (π-t)/2))
    have hc := cos_two_mul ((π-t)/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), cos_pi_sub] at hc
    nlinarith [sin_sq_add_cos_sq ((π-t)/2), neg_one_le_cos θ, sq_nonneg (π-t)]
  have hb : √(2 - cos t) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [neg_one_le_cos t]⟩
  unfold weight
  dsimp
  rw [← one_div]
  apply div_le_div₀ (by linarith [cos_le_one t]) (by linarith [cos_le_one t]) (by positivity)
  · calc
      _ ≤ 2 * 2 * (π-t) := by gcongr
      _ = _ := by ring

/-- Away from the right endpoint the weights are uniformly bounded above,
even as the turning angle tends to π. -/
theorem weight_upper {t c d θ : ℝ} (ht : 0 ≤ t) (htc : t ≤ c)
    (hcd : c < d) (hdθ : d ≤ θ) (hθ : θ < π) :
    weight 2 θ t ≤ 6 / √(cos c - cos d) := by
  have hm := strictAntiOn_cos
  have h1 := hm.antitoneOn (show t ∈ Icc 0 π by constructor <;> linarith)
    (show c ∈ Icc 0 π by constructor <;> linarith) htc
  have h2 := hm (show c ∈ Icc 0 π by constructor <;> linarith)
    (show d ∈ Icc 0 π by constructor <;> linarith) hcd
  have h3 := hm.antitoneOn (show d ∈ Icc 0 π by constructor <;> linarith)
    (show θ ∈ Icc 0 π by constructor <;> linarith) hdθ
  have hs : 1 ≤ √(2 - cos t) := by
    simpa using sqrt_le_sqrt (show 1 ≤ 2-cos t by linarith [cos_le_one t])
  have hd : √(cos c - cos d) ≤ √(2 - cos θ - (2 - cos t)) :=
    sqrt_le_sqrt (by linarith)
  unfold weight
  dsimp
  apply div_le_div₀ (by norm_num) (by linarith [neg_one_le_cos θ,cos_le_one t]) (sqrt_pos.mpr (sub_pos.mpr h2))
  · exact hd.trans (le_mul_of_one_le_left (by positivity) (by linarith))



/-- The sign proof uses the half interval only. -/
theorem even_response {θ : ℝ} (hθ : 0 < θ)
    (hi : IntervalIntegrable (fun t => weight 2 θ t * X n a w 1 0 t) volume (-θ) θ) :
    response n a w 2 θ 1 0 = 2 * ∫ t in 0..θ, weight 2 θ t * X n a w 1 0 t := by
  let f := fun t => weight 2 θ t * X n a w 1 0 t
  have h : (fun t => f (-t)) = f := by
    funext t
    simp only [f, weight, X, u, v, mul_neg, cos_neg, sin_neg]
    ring
  have h1 : IntervalIntegrable f volume (-θ) 0 := by
    apply hi.mono_set
    rw [uIcc_of_le (by linarith : -θ ≤ 0),uIcc_of_le (by linarith : -θ ≤ θ)]
    exact Icc_subset_Icc_right hθ.le
  have h2 : IntervalIntegrable f volume 0 θ := by
    apply hi.mono_set
    rw [uIcc_of_le hθ.le,uIcc_of_le (by linarith : -θ ≤ θ)]
    exact Icc_subset_Icc_left (by linarith)
  have hh := intervalIntegral.integral_comp_neg (a := 0) (b := θ) f
  rw [h, neg_zero] at hh
  change (∫ t in -θ..θ, f t) = 2 * ∫ t in 0..θ, f t
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ← hh, two_mul]


/-- The radial projection is continuous including at the mirrors. -/
theorem continuous_X (n a w x y : ℝ) : Continuous (X n a w x y) := by
  unfold X u v
  fun_prop

private theorem restrict_half {f : ℝ → ℝ} {θ l r : ℝ}
    (hf : IntervalIntegrable f volume (-θ) θ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ θ) : IntervalIntegrable f volume l r := by
  apply hf.mono_set
  rw [uIcc_of_le hlr, uIcc_of_le (by linarith : -θ ≤ θ)]
  exact Icc_subset_Icc (by linarith) hr

/-- A regular angle with strictly positive weighted response exists
arbitrarily near the well floor. -/
theorem positive_near_floor {b : ℝ} (hb : 0 < b) (hbπ : b < π)
    (hi : ∀ θ ∈ Ioo 0 π, IntervalIntegrable (fun t => weight 2 θ t * X n a w 1 0 t)
      volume (-θ) θ) :
    ∃ θ ∈ Ioo 0 b, 0 < response n a w 2 θ 1 0 := by
  obtain ⟨δ,hδ,h⟩ := (Metric.continuousAt_iff (a := 0)).mp
    (continuous_X n a w 1 0).continuousAt (1/2) (by norm_num)
  obtain ⟨θ, hθ, hm⟩ := exists_between (lt_min hb hδ)
  obtain ⟨htb,htδ⟩ := lt_min_iff.mp hm
  have hθπ := htb.trans hbπ
  have ht := hi θ ⟨hθ,hθπ⟩
  refine ⟨θ, ⟨hθ,htb⟩, ?_⟩
  rw [even_response hθ ht]
  have hl : (∫ _t in (0:ℝ)..θ, (4*π)⁻¹ * (1/2)) ≤
      ∫ t in 0..θ, weight 2 θ t * X n a w 1 0 t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hθ.le intervalIntegrable_const
      (restrict_half ht le_rfl hθ.le le_rfl)
    intro t hmem
    have hx := h (x := t) (by simpa [Real.dist_eq,abs_of_pos hmem.1] using hmem.2.trans htδ)
    rw [Real.dist_eq, (initial ..).1] at hx
    have hu : (4*π)⁻¹ ≤ weight 2 θ t := by
      refine le_trans ?_ (weight_lower hmem.1.le hmem.2 hθπ)
      exact inv_anti₀ (by linarith [hmem.2]) (by linarith [hmem.1])
    exact mul_le_mul hu (by linarith [(abs_lt.mp hx).1]) (by norm_num)
      (le_trans (by positivity) hu)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hl
  exact mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) hl)


/-- A uniform negative tail beats any fixed contribution from the interior. -/
private theorem log_witness {c d m : ℝ} (hcd : c < d) (hd : d < π) (hm : 0 < m)
    (C : ℝ) : ∃ θ ∈ Ioo d π, C + (-m) * log ((π-c)/(π-θ)) < 0 := by
  let z := max (C/m) (log ((π-c)/(π-d))) + 1
  have hz : log ((π-c)/(π-d)) < z := by unfold z; linarith [le_max_right (C/m) (log ((π-c)/(π-d)))]
  have hk : C/m < z := by unfold z; linarith [le_max_left (C/m) (log ((π-c)/(π-d)))]
  have he := exp_lt_exp.mpr hz
  rw [exp_log (by exact div_pos (by linarith) (by linarith))] at he
  have ha : 0 < π-c := by linarith
  have hδ : (π-c)/exp z < π-d := by
    apply (div_lt_iff₀ (exp_pos _)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ (by linarith : 0 < π-d)).mp he
  refine ⟨π - (π-c)/exp z, ⟨by linarith,sub_lt_self _ (by positivity)⟩,?_⟩
  rw [sub_sub_cancel, show (π-c)/((π-c)/exp z) = exp z by field_simp, log_exp]
  linarith [(div_lt_iff₀ hm).mp hk]


/-- Uniform upper estimate on the horizontal response by integration
of an inverse-distance majorant with negative coefficient. -/
private theorem upper_estimate {c d θ m C : ℝ} (hc : 0 < c) (hcd : c < d)
    (hdθ : d < θ) (hθ : θ < π) (hm : 0 < m) (hC : 0 ≤ C)
    (interior : ∀ t ∈ Icc 0 c, X n a w 1 0 t ≤ C)
    (tail : ∀ t ∈ Icc c π, X n a w 1 0 t ≤ -(4*m))
    (hi : IntervalIntegrable (fun t => weight 2 θ t * X n a w 1 0 t) volume (-θ) θ) :
    response n a w 2 θ 1 0 ≤
      2*(c*(6 / √(cos c-cos d)*C) + (-m) * log ((π-c)/(π-θ))) := by
  have hcθ := hcd.trans hdθ
  have ht := hc.trans hcθ
  rw [even_response ht hi, ← intervalIntegral.integral_add_adjacent_intervals
    (restrict_half hi le_rfl hc.le hcθ.le) (restrict_half hi hc.le hcθ.le le_rfl)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · have hh : (∫ t in 0..c, weight 2 θ t * X n a w 1 0 t) ≤
        ∫ _t in (0:ℝ)..c, 6 / √(cos c-cos d)*C := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hc.le
        (restrict_half hi le_rfl hc.le hcθ.le) intervalIntegrable_const
      intro t h
      have hp : 0 < π-t := by linarith [h.2]
      have hw0 : 0 ≤ weight 2 θ t :=
        le_trans (by positivity) (weight_lower h.1.le (h.2.trans hcθ) hθ)
      exact (mul_le_mul_of_nonneg_left (interior t ⟨h.1.le,h.2.le⟩) hw0).trans
        (mul_le_mul_of_nonneg_right (weight_upper h.1.le h.2.le hcd hdθ.le hθ) hC)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hh
    exact hh
  · have hi' : IntervalIntegrable (fun t => (-m)*(π-t)⁻¹) volume c θ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hcθ.le]
      exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
        (fun t h => ne_of_gt (by change 0 < π-t; linarith [h.2])))
    have hh : (∫ t in c..θ, weight 2 θ t * X n a w 1 0 t) ≤
        ∫ t in c..θ, (-m)*(π-t)⁻¹ := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hcθ.le
        (restrict_half hi hc.le hcθ.le le_rfl) hi'
      intro t h
      have hp : 0 < π-t := by linarith [h.2]
      have hl := weight_lower (hc.trans h.1).le h.2 hθ
      calc
        _ ≤ weight 2 θ t * (-(4*m)) := mul_le_mul_of_nonneg_left
          (tail t ⟨h.1.le,(h.2.trans hθ).le⟩) (le_trans (by positivity) hl)
        _ ≤ (4*(π-t))⁻¹ * (-(4*m)) := mul_le_mul_of_nonpos_right hl (by linarith)
        _ = _ := by field_simp
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹) π,
      integral_inv_of_pos (by linarith) (by linarith)] at hh
    exact hh


/-- If the oscillatory factor is strictly negative at π, the response
is unbounded below in every left neighbourhood of π. -/
theorem negative_near_peak {b : ℝ} (hb : 0 < b) (hbπ : b < π)
    (hx : X n a w 1 0 π < 0)
    (hi : ∀ θ ∈ Ioo 0 π, IntervalIntegrable (fun t => weight 2 θ t * X n a w 1 0 t)
      volume (-θ) θ) (K : ℝ) :
    ∃ θ ∈ Ioo b π, response n a w 2 θ 1 0 < K := by
  let m := -X n a w 1 0 π / 8
  have hm : 0 < m := by unfold m; linarith
  have h := continuous_X n a w 1 0
  obtain ⟨δ,hδ,hu⟩ := (Metric.continuousAt_iff (a := π)).mp h.continuousAt
    (4*m) (by positivity)
  obtain ⟨c,hc,hcπ⟩ := exists_between (max_lt hbπ (show π-δ < π by linarith))
  obtain ⟨hbc,hcδ⟩ := max_lt_iff.mp hc
  have hc0 := hb.trans hbc
  obtain ⟨d,hcd,hdπ⟩ := exists_between hcπ
  have tail : ∀ t ∈ Icc c π, X n a w 1 0 t ≤ -(4*m) := by
    intro t ht
    have he := hu (x := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1,ht.2])
    rw [Real.dist_eq, abs_lt] at he
    unfold m at *
    linarith [he.2]
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := c)).exists_bound_of_continuousOn h.continuousOn
  have interior : ∀ t ∈ Icc 0 c, X n a w 1 0 t ≤ |C| := by
    intro t ht
    exact (le_abs_self _).trans ((hC t ht).trans (le_abs_self _))
  obtain ⟨θ,ht,hk⟩ := log_witness hcd hdπ hm (c*(6 / √(cos c-cos d)*|C|) - K/2)
  have hθ := hcd.trans ht.1
  have hθ0 := hc0.trans hθ
  have he := upper_estimate hc0 hcd ht.1 ht.2 hm (abs_nonneg _) interior tail
    (hi θ ⟨hθ0,ht.2⟩)
  exact ⟨θ, ⟨hbc.trans hθ,ht.2⟩, by linarith⟩

/-- The low-frequency quadrupole has a simultaneous zero of its two
response integrals under the regular-well integrability and continuity
conditions. No numerical bracket is used. -/
theorem low_frequency_zero
    (hi : ∀ θ ∈ Ioo 0 π, IntervalIntegrable (fun t => weight 2 θ t * X 3 (5/2) omega 1 0 t)
      volume (-θ) θ)
    (hc : ContinuousOn (fun θ => response 3 (5/2) omega 2 θ 1 0) (Ioo 0 π)) :
    ∃ θ ∈ Ioo 0 π, response 3 (5/2) omega 2 θ 1 0 = 0 ∧
      response 3 (5/2) omega 2 θ 0 1 = 0 := by
  obtain ⟨b,hb,hbπ⟩ := exists_between pi_pos
  obtain ⟨l,hl,hpos⟩ := positive_near_floor hb hbπ hi
  obtain ⟨r,hr,hneg⟩ := negative_near_peak hb hbπ opposite_signs.2 hi 0
  have sub : Icc l r ⊆ Ioo 0 π := Icc_subset_Ioo hl.1 hr.2
  obtain ⟨θ,hθ,he⟩ := cancellation (hl.2.trans hr.1).le (hc.mono sub) hpos hneg
  exact ⟨θ, sub (Ioo_subset_Icc_self hθ), he⟩

end PlasmaLean.Circular.Rotation
