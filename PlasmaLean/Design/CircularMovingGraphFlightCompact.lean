/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFlightBound

/-! # Repeated redirections up to quadratic time on compact interior sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical




variable {X : Run} {B : Space → Space} {U K W S : Set Space} {a h k R V v p L : ℝ}


theorem runs_exist (vac : VacuumField W B) (cp : IsCompact K) (sub : K ⊆ W)
    (pl : 0 < L) (a : ℝ) :
    ∃ X, Physical X (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' K) a := by
  choose X V data using flight_exists_dilate vac cp sub pl a
  exact ⟨X,fun x u => ⟨V x u,data x u⟩⟩

theorem compact_risk (vac : VacuumField W B) (cp : IsCompact K) (sub : K ⊆ W)
    (op : IsOpen U) (uk : U ⊆ K) (cs : IsCompact S) (su : S ⊆ U)
    (a : ℝ) (ph : 0 < h) (pv : 0 < V) {δ : ℝ} (pd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, 0 < L ∧
      ∀ X, Physical X (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' K) a →
      ∀ n : ℕ, n*h ≤ c*L^2 → ∀ x ∈ S, ∀ v ≤ V, ∀ p,
        Risk X ((fun x => L • x) '' U) v h n (L • x) p → p ≤ δ := by
  obtain ⟨k,pk,lip⟩ := flight_lipschitz vac cp sub
  obtain ⟨r,pr,guard⟩ := cs.exists_thickening_subset_open op su
  let d := r/2
  have dd : 0 < d := half_pos pr
  let C := (V*h)^2+d*(4*|a| *k*V^2*h^3)
  have pc : 0 < C := by unfold C; positivity
  let c := δ*d^2*h/C
  refine ⟨c,by unfold c; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (V*h/d)] with L hL
  have pl : 0 < L := lt_trans (by positivity) hL
  refine ⟨pl,?_⟩
  intro X phys n hn x hx v cap p risk
  have incl : ball (L • x) (2*(L*d)) ⊆ (fun x => L • x) '' U := by
    intro y hy
    refine ⟨L⁻¹ • y,guard (mem_thickening_iff.mpr ⟨x,hx,?_⟩),smul_inv_smul₀ pl.ne' y⟩
    rw [dist_eq_norm,show L⁻¹ • y - x = L⁻¹ • (y - L • x) by rw [smul_sub,inv_smul_smul₀ pl.ne'],
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pl),inv_mul_lt_iff₀ pl]
    rw [mem_ball,dist_eq_norm] at hy
    simpa only [show 2*(L*d) = L*r by unfold d; ring] using hy
  have h₀ := physical_bound phys (image_mono uk) (flight_lipschitz_dilate pl lip)
    ph (div_pos pk pl) pv cap (mul_pos pl dd) incl ((div_lt_iff₀ dd).mp hL).le risk
  rw [show (V*h)^2+L*d*(4*|a| *(k/L)*V^2*h^3) = C by unfold C; field_simp] at h₀
  apply (mul_le_mul_iff_right₀ (show 0 < (L*d)^2 by positivity)).mp
  apply h₀.trans
  have e := mul_le_mul_of_nonneg_right hn pc.le
  apply (mul_le_mul_iff_left₀ ph).mp
  calc
    _ = n*h*C := by ring
    _ ≤ _ := e
    _ = _ := by unfold c; field_simp

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
