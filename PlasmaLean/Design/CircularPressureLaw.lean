/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTraceContact
public import PlasmaLean.Design.CircularExteriorPressure

/-! # Necessary period laws for exact one-sided pressure traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {K B X Y Z : ℝ × ℝ → Space} {m l r s t u : ℝ}

/-- Squared field increase 2t with a positive toroidal period. -/
def ExactPressureTrace (K B X : ℝ × ℝ → Space) (t m : ℝ) : Prop :=
  TraceForm K X 1 m ∧ 0 < m ∧ ∀ q, ‖X q‖^2 = ‖B q‖^2 + 2*t

theorem ExactPressureTrace.period_lt (x : ExactPressureTrace K B X s m)
    (y : ExactPressureTrace K B Y t l) (st : s < t) : m < l := by
  apply lt_of_le_of_lt (le_abs_self _)
  exact x.1.period_lt y.1 y.2.1 (fun q => by rw [x.2.2,y.2.2]; linarith)

theorem ExactPressureTrace.period_eq (x : ExactPressureTrace K B X t m)
    (y : ExactPressureTrace K B Y t l) (nz : ∀ q, Y q ≠ 0) : m = l := by
  obtain ⟨q,e⟩ := x.1.contact y.1 y.2.1.ne'
  have pos := norm_pos_iff.mpr (nz q)
  have norm : ‖X q‖ = ‖Y q‖ := by
    nlinarith [x.2.2 q,y.2.2 q,norm_nonneg (X q)]
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos x.2.1 y.2.1)] at norm
  exact (div_eq_one_iff_eq y.2.1.ne').mp (mul_right_cancel₀ pos.ne' (norm.trans (one_mul _).symm))

theorem ExactPressureTrace.strict_concavity (x : ExactPressureTrace K B X s m)
    (y : ExactPressureTrace K B Y t l) (st : s < t) {a b : ℝ} (pa : 0 < a) (pb : 0 < b)
    (sum : a+b = 1) (z : ExactPressureTrace K B Z (a*s+b*t) r) : a*m+b*l < r := by
  apply lt_of_le_of_lt (le_abs_self _)
  apply ((x.1.smul a).add (y.1.smul b)).period_lt z.1 z.2.1
  intro q
  have diff : X q - Y q ≠ 0 := by
    intro e
    have h := x.2.2 q
    rw [sub_eq_zero.mp e,y.2.2] at h
    linarith
  have gap := mul_pos (mul_pos pa pb) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr diff))
  have id : ‖a • X q + b • Y q‖^2 + a*b*‖X q-Y q‖^2 =
      (a+b)*(a*‖X q‖^2+b*‖Y q‖^2) := by
    rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    ring
  rw [sum,x.2.2,y.2.2] at id
  rw [z.2.2]
  linarith [congrArg (fun v => v*‖B q‖^2) sum]

/-- The pressure parameter of any exact trace with this period lies between
the minimum and maximum pressure changes of every competing closed trace. -/
theorem ExactPressureTrace.contact_value (x : ExactPressureTrace K B X t m)
    (y : TraceForm K Y 1 m) : ∃ q, ‖Y q‖^2 - ‖B q‖^2 = 2*t := by
  obtain ⟨q,e⟩ := y.contact x.1 x.2.1.ne'
  rw [div_self x.2.1.ne',one_smul] at e
  exact ⟨q,by rw [e,x.2.2]; ring⟩

/-- For positive jumps, any exact exterior period must agree with the
quartic prediction through fourth order, uniformly over all exact solutions. -/
theorem IrrationalTorus.period_constraint {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (h : IrrationalTorus p R z ι) (hh : IsHarmonic p) :
    let K := torusMap R z
    let B := target p ∘ K
    ∃ (C : ℝ) (U : ℝ → ℝ × ℝ → Space) (m : ℝ → ℝ), 0 < C ∧ U 0 = B ∧ m 0 = 4*π ∧ QuarticPeriod m ∧
      ∀ᶠ t : ℝ in 𝓝 0, 0 < m t ∧ TraceForm K (U t) 1 (m t) ∧
        (∀ q, |‖U t q‖^2 - ‖B q‖^2 - 2*t| ≤ C*|t|^5) ∧
        (0 ≤ t → ∀ Y l, ExactPressureTrace K B Y t l → |m t / l - 1| ≤ C*|t|^5) := by
  intro K B
  obtain ⟨X,a,hx,dx⟩ := h.solve_trace 13 (by norm_num) (g := fun _ => 1)
    contDiff_const (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨A,pa,ba⟩ := periodic_bound hx.1.continuous hx.2.1 hx.2.2.1
  obtain ⟨D,U,m,pd,u0,m0,poly,form,small⟩ := h.quartic_pressure hh
  refine ⟨D+A*D,U,m,by positivity,u0,m0,poly,?_⟩
  filter_upwards [small] with t data
  have le : D*|t|^5 ≤ (D+A*D)*|t|^5 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine ⟨data.1,form t,fun q => ((data.2 q).2).trans le,?_⟩
  intro ht Y l y
  obtain ⟨q,e⟩ := (form t).contact y.1 y.2.1.ne'
  have lower : 1 ≤ A*‖Y q‖^2 := by
    have b := abs_real_inner_le_norm (X q) (B q)
    have eq : ⟪X q,B q⟫ = 1 := dx q
    rw [eq,abs_one] at b
    have sq := pow_le_pow_left₀ zero_le_one b 2
    rw [mul_pow,one_pow] at sq
    rw [y.2.2]
    exact sq.trans (mul_le_mul (ba q) (by linarith) (by positivity) pa.le)
  have err : |‖U t q‖^2 - ‖B q‖^2 - 2*t| ≤ D*|t|^5 := (data.2 q).2
  have id : ‖U t q‖^2 - ‖B q‖^2 - 2*t =
      (m t/l - 1)*(m t/l + 1)*‖Y q‖^2 := by
    rw [e,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,y.2.2]
    ring
  rw [id,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖Y q‖),
    abs_of_pos (add_pos (div_pos data.1 y.2.1) one_pos)] at err
  have scale : 1 ≤ (m t/l + 1)*(A*‖Y q‖^2) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (div_pos data.1 y.2.1).le) lower
  calc
    _ ≤ |m t/l-1| * ((m t/l+1)*(A*‖Y q‖^2)) :=
      le_mul_of_one_le_right (abs_nonneg _) scale
    _ = A * (|m t/l-1| *(m t/l+1)*‖Y q‖^2) := by ring
    _ ≤ A * (D*|t|^5) := mul_le_mul_of_nonneg_left err pa.le
    _ ≤ _ := by linarith [show 0 ≤ D*|t|^5 by positivity]

end PlasmaLean.Circular.Construction.Flow
