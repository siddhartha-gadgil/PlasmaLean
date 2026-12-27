/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFlightCompact

/-! # Uniform interior estimates with a prescribed unfinished flight -/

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



def leg (X : Run) (U : Set Space) (x u : Space) (t p : ℝ) : ℝ :=
  if ∀ s ∈ Icc 0 t, X x u s ∈ U then p else 1

theorem compact_prefix (vac : VacuumField W B) (cp : IsCompact K) (sub : K ⊆ W)
    (op : IsOpen U) (uk : U ⊆ K) (cs : IsCompact S) (su : S ⊆ U)
    (a : ℝ) (ph : 0 < h) (pv : 0 < V) {δ : ℝ} (pd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, 0 < L ∧
      ∀ X, Physical X (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' K) a →
      ∀ n : ℕ, ∀ t ∈ Icc 0 h, n*h+t ≤ c*L^2 → ∀ x ∈ (fun x => L • x) '' S,
        ∀ u : Space, ‖u‖ ≤ V → ∀ p,
        Risk X ((fun x => L • x) '' U) ‖u‖ h n (X x u t) p →
        leg X ((fun x => L • x) '' U) x u t p ≤ δ := by
  obtain ⟨r,pr,guard⟩ := cs.exists_cthickening_subset_open op su
  obtain ⟨c,pc,go⟩ := compact_risk vac cp sub op uk cs.cthickening guard a ph pv pd
  refine ⟨c,pc,?_⟩
  filter_upwards [eventually_gt_atTop (V*h/r),go] with L hl data
  have pl := data.1
  refine ⟨pl,?_⟩
  rintro X phys n t ht hn _ ⟨x,hx,rfl⟩ u hu p risk
  obtain ⟨f,st,_,sp,dx,_⟩ := phys (L • x) u
  have safe (s : ℝ) (hs : s ∈ Icc 0 t) :
      L⁻¹ • X (L • x) u s ∈ cthickening r S := by
    have e := flight_displacement (show s ∈ Icc 0 h from ⟨hs.1,hs.2.trans ht.2⟩)
      (fun t _ => dx t) (fun t _ => (sp t).le.trans hu)
    rw [st] at e
    apply thickening_subset_cthickening
    refine mem_thickening_iff.mpr ⟨x,hx,?_⟩
    rw [dist_eq_norm,show L⁻¹ • X (L • x) u s - x = L⁻¹ • (X (L • x) u s - L • x)
      by rw [smul_sub,inv_smul_smul₀ pl.ne'],norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pl),inv_mul_lt_iff₀ pl]
    exact e.trans_lt ((div_lt_iff₀ pr).mp hl)
  unfold leg
  rw [ite_eq_left (show ∀ s ∈ Icc 0 t, X (L • x) u s ∈ (fun x => L • x) '' U from
    fun s hs => ⟨_,guard (safe s hs),smul_inv_smul₀ pl.ne' _⟩)]
  apply data.2 X phys n ((le_add_of_nonneg_right ht.1).trans hn) _
    (safe t (right_mem_Icc.mpr ht.1)) _ hu
  rwa [smul_inv_smul₀ pl.ne']

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
