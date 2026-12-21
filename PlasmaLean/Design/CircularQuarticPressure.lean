/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureCoefficients
public import PlasmaLean.Design.CircularPressureExpansion
public import PlasmaLean.Design.CircularTraceContact

/-! # Uniform fifth-order pressure error with the interior field fixed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {R z : ℝ → ℝ → ℝ} {ι : ℝ}

def QuarticPeriod (m : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, 0 < a ∧ b < 0 ∧ ∀ t : ℝ, m t = 4*π+t*a+t^2*b+t^3*c+t^4*d

def PressureJet (K B : ℝ × ℝ → Space) (m : ℝ → ℝ) : Prop :=
  ∃ (X Y : ℝ × ℝ → Space) (a b c d : ℝ),
    TraceForm K X 13 a ∧ TraceForm K Y 9 b ∧
    (∀ q, ⟪X q,B q⟫ = 1 ∧ ⟪Y q,B q⟫ = -‖X q‖^2 / 2) ∧
    ∀ t : ℝ, m t = 4*π+t*a+t^2*b+t^3*c+t^4*d

theorem IrrationalTorus.quartic_pressure_jet (h : IrrationalTorus p R z ι) (hh : IsHarmonic p) :
    let K := torusMap R z
    ∃ (C : ℝ) (U : ℝ → ℝ × ℝ → Space) (m : ℝ → ℝ), 0 < C ∧
      U 0 = target p ∘ K ∧ m 0 = 4*π ∧ QuarticPeriod m ∧ PressureJet K (target p ∘ K) m ∧
      (∀ t, TraceForm K (U t) 1 (m t)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, 0 < m t ∧ ∀ q, U t q ≠ 0 ∧
        |‖U t q‖^2 - ‖target p (K q)‖^2 - 2*t| ≤ C*|t|^5 := by
  intro K
  obtain ⟨X,Y,Z,W,a,b,c,d,hx,hy,hz,hw,eq⟩ := h.pressure_coefficients
  obtain ⟨A,pa,ba⟩ := periodic_bound hx.1.continuous hx.2.1 hx.2.2.1
  obtain ⟨B,pb,bb⟩ := periodic_bound hy.1.continuous hy.2.1 hy.2.2.1
  obtain ⟨D,pd,bd⟩ := periodic_bound hz.1.continuous hz.2.1 hz.2.2.1
  obtain ⟨E,pe,be⟩ := periodic_bound hw.1.continuous hw.2.1 hw.2.2.1
  let M := A+B+D+E
  have pm : 0 < M := by unfold M; positivity
  let U := fun (t : ℝ) q => target p (K q)+t•X q+t^2•Y q+t^3•Z q+t^4•W q
  let m := fun t : ℝ => 4*π+t*a+t^2*b+t^3*c+t^4*d
  have init : m 0 = 4*π := by simp [m]
  have cm : Continuous m := by unfold m; fun_prop
  refine ⟨10*M,U,m,by positivity,by ext; simp [U],init,?_,?_,?_,?_⟩
  · refine ⟨a,b,c,d,?_,?_,fun _ => rfl⟩
    · obtain ⟨q,e⟩ := (hx.of_le (by norm_num : 1 ≤ 13)).contact (h.seed_form hh)
        (by positivity)
      have dot := (eq q).1
      rw [e,Function.comp_apply,real_inner_smul_left,real_inner_self_eq_norm_sq] at dot
      by_contra! ha
      exact (show a/(4*π)*‖target p (K q)‖^2 ≤ 0 from
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg ha (by positivity))
          (sq_nonneg _)).not_gt (dot.symm ▸ one_pos)
    · obtain ⟨q,e⟩ := (hy.of_le (by norm_num : 1 ≤ 9)).contact (h.seed_form hh)
        (by positivity)
      have dot := (eq q).2.1
      rw [e,Function.comp_apply,real_inner_smul_left,real_inner_self_eq_norm_sq] at dot
      have nz : X q ≠ 0 := fun z => by simpa [z] using (eq q).1
      by_contra! hb
      have pos : 0 ≤ b/(4*π)*‖target p (K q)‖^2 := by positivity
      change b/(4*π)*‖target p (K q)‖^2 = _ at dot
      linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nz)]
  · exact ⟨X,Y,a,b,c,d,hx,hy,fun q => ⟨(eq q).1,(eq q).2.1⟩,fun _ => rfl⟩
  · intro t
    exact ((((h.seed_form hh).add ((hx.of_le (by norm_num : 1 ≤ 13)).smul t)).add
      ((hy.of_le (by norm_num : 1 ≤ 9)).smul (t^2))).add
      ((hz.of_le (by norm_num : 1 ≤ 5)).smul (t^3))).add (hw.smul (t^4))
  have ce : Continuous (fun t : ℝ => 10*M*|t|^5-2*t) := by fun_prop
  have ep : 0 < m 0 := by rw [init]; positivity
  have small : 10*M*|(0:ℝ)|^5-2*0 < 1/A := by simpa using one_div_pos.mpr pa
  filter_upwards [cm.continuousAt.eventually (lt_mem_nhds ep),
    ce.continuousAt.eventually (gt_mem_nhds small),
    Metric.ball_mem_nhds (0:ℝ) one_pos] with t mt st lt
  refine ⟨mt,?_⟩
  intro q
  obtain ⟨dx,dy,dz,dw⟩ := eq q
  have err : |‖U t q‖^2 - ‖target p (K q)‖^2 - 2*t| ≤ 10*M*|t|^5 :=
    pressure_expansion dx dy dz dw (by unfold M; linarith [ba q])
      (by unfold M; linarith [bb q]) (by unfold M; linarith [bd q])
      (by unfold M; linarith [be q]) (by exact le_of_lt (by simpa [Metric.mem_ball,Real.dist_eq] using lt))
  refine ⟨?_,err⟩
  intro zero
  have cauchy := abs_real_inner_le_norm (X q) (target p (K q))
  rw [dx,abs_one] at cauchy
  have lower : 1/A ≤ ‖target p (K q)‖^2 := by
    rw [div_le_iff₀ pa,mul_comm]
    have sq := pow_le_pow_left₀ zero_le_one cauchy 2
    rw [mul_pow,one_pow] at sq
    exact sq.trans (mul_le_mul_of_nonneg_right (ba q) (sq_nonneg _))
  rw [zero,norm_zero] at err
  change 10*M*|t|^5-2*t < 1/A at st
  linarith [(abs_le.mp err).1]

theorem IrrationalTorus.quartic_pressure (h : IrrationalTorus p R z ι) (hh : IsHarmonic p) :
    let K := torusMap R z
    ∃ (C : ℝ) (U : ℝ → ℝ × ℝ → Space) (m : ℝ → ℝ), 0 < C ∧
      U 0 = target p ∘ K ∧ m 0 = 4*π ∧ QuarticPeriod m ∧
      (∀ t, TraceForm K (U t) 1 (m t)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, 0 < m t ∧ ∀ q, U t q ≠ 0 ∧
        |‖U t q‖^2 - ‖target p (K q)‖^2 - 2*t| ≤ C*|t|^5 := by
  obtain ⟨C,U,m,cp,init,m0,poly,_,form,small⟩ := h.quartic_pressure_jet hh
  exact ⟨C,U,m,cp,init,m0,poly,form,small⟩

end PlasmaLean.Circular.Construction.Flow
