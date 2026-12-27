/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageTest
public import PlasmaLean.Design.CircularMovingGraphRelFlightForce
import Mathlib.Analysis.InnerProductSpace.Trace


/-! # Relativistic Lorentz driver -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight
open Set MeasureTheory

open scoped NNReal

open Fields Collision Average
open scoped RealInnerProductSpace
open Filter Topology
variable {m : ℝ} (q : ℝ) (E B : Field) (hm : 0 < m) (s t : ℝ) (x : Point)

theorem light :
    ‖((lorentz q E B hm).run s t x).1 - x.1‖ ≤ |t-s| := by
  let d := lorentz q E B hm
  have u (r : ℝ) : HasDerivAt (fun a => (d.run s a x).1) (V m (d.run s r x).2) r :=
    (ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivAt r (d.ode s r x)
  have a := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun r _ => (u r).differentiableAt)
    (fun r _ => by rw [(u r).deriv]; exact V_bound hm _) (mem_univ s) (mem_univ t)
  simpa [d] using a

theorem work :
    HasDerivAt (fun a => ‖((lorentz q E B hm).run s a x).2‖^2)
      (2*(q * ⟪((lorentz q E B hm).run s t x).2,E.val t ((lorentz q E B hm).run s t x).1⟫)) t := by
  let d := lorentz q E B hm
  let y := d.run s t x
  have u : HasDerivAt (fun a => (d.run s a x).2)
      (q • (E.val t y.1 + cross (V m y.2) (B.val t y.1))) t :=
    (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt.comp_hasDerivAt t (d.ode s t x)
  have z : ⟪y.2,cross (V m y.2) (B.val t y.1)⟫ = 0 := by
    change ⟪y.2,crossBilinear ((H m y.2)⁻¹ • y.2) (B.val t y.1)⟫ = _
    rw [map_smul]
    change ⟪y.2,(H m y.2)⁻¹ • cross y.2 _⟫ = _
    rw [real_inner_smul_right,inner_cross_left_self,mul_zero]
  have a := u.norm_sq
  rw [real_inner_smul_right,inner_add_right,z,add_zero] at a
  exact a

/-- Magnetic deflection has no effect on growth of the momentum norm.
Regularizing the norm makes the estimate valid even through zero. -/
theorem momentum :
    |‖((lorentz q E B hm).run s t x).2‖ - ‖x.2‖| ≤ |q| * E.bound * |t-s| := by
  let d := lorentz q E B hm
  let p := fun u => (d.run s u x).2
  have b : ∀ δ : ℝ, 0 < δ → ‖H δ (p t) - H δ (p s)‖ ≤ |q| * E.bound*‖t-s‖ := by
    intro δ pd
    have w (r : ℝ) : HasDerivAt (fun a => H δ (p a))
        (2*(q*⟪p r,E.val r (d.run s r x).1⟫)/(2*H δ (p r))) r :=
      ((work q E B hm s r x).const_add (δ^2)).sqrt (by positivity)
    apply convex_univ.norm_image_sub_le_of_norm_deriv_le (fun r _ => (w r).differentiableAt)
      _ (mem_univ s) (mem_univ t)
    intro r _
    have pos := pd.trans_le (energy_mass δ (p r))
    rw [(w r).deriv,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 2*H δ (p r)),
      abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by positivity)]
    have u := (abs_real_inner_le_norm _ _).trans (mul_le_mul (energy_norm δ (p r))
      (E.size r (d.run s r x).1) (norm_nonneg _) pos.le)
    linarith [mul_le_mul_of_nonneg_left u (abs_nonneg q)]
  have c : Continuous (fun δ => ‖H δ (p t) - H δ (p s)‖) := by unfold H; fun_prop
  have a := le_of_tendsto (c.continuousWithinAt (s := Ioi 0) (x := 0))
    (show ∀ᶠ δ in 𝓝[>] (0:ℝ), ‖H δ (p t)-H δ (p s)‖ ≤ |q| * E.bound*‖t-s‖ from
      (eventually_mem_nhdsWithin).mono b)
  simpa [p,H,d] using a
