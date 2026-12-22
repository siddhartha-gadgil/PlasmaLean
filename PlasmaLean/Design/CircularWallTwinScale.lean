/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTwin

/-! # Normalization and monotonicity of two-scale face tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

namespace ClockFace

variable {i : ClockFace} {T : FaceTest} {C B E D s h r a : ℝ} {b : Loss}

theorem Twin.scale (p : i.Twin T C B E D s h r a b) {A : ℝ} {S : Finset FaceMode}
    (low : i.Low T A S) (pd : 0 < D) :
    ∃ T' : FaceTest, i.Twin T' C B (E/D) 1 s h r (a/D) b ∧ i.Low T' (A/D) S := by
  let T' : FaceTest := ((Real.sqrt D : ℂ)⁻¹) • T
  have scale (φ) : ‖T' φ‖^2 = ‖T φ‖^2 / D := by
    simp only [T',LinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,inv_pow,sq_abs,Real.sq_sqrt pd.le,div_eq_inv_mul]
  have weight (φ) : ‖weightTest T' i.speed φ‖^2 = ‖weightTest T i.speed φ‖^2 / D :=
    scale _
  have aux {K X : Map3} {L t : ℝ} (test : PhysicalTest T K X L E 0 t) :
      PhysicalTest T' K X L (E/D) 0 t := by
    intro U du F af per
    rw [scale]
    exact (div_le_div_of_nonneg_right (test U du F af per) pd.le).trans_eq (by ring)
  refine ⟨T',⟨?_,?_,aux p.inside,aux p.localTest,?_⟩,?_,?_⟩
  · simp only [modes,weight]
    simpa only [modes,div_self pd.ne'] using p.mass.div_const D
  · intro φ c
    rw [weight,one_mul]
    exact (div_le_iff₀ pd).mpr (by rw [mul_comm]; exact p.dual φ c)
  · intro U du F af per
    rw [scale]
    exact (div_le_div_of_nonneg_right (p.full U du F af per) pd.le).trans_eq (by ring)
  · rw [scale]
    exact div_le_div_of_nonneg_right low.1 pd.le
  · intro k hk
    rw [scale]
    exact div_le_div_of_nonneg_right (low.2 k hk) pd.le

theorem Twin.raise (p : i.Twin T C B E D s h r a b) {G : ℝ} (pc : 0 < C) (pb : 0 < B)
    (ps : 0 < s) (ph : 0 < h) (pr : 0 < r) (eg : E ≤ G) :
    i.Twin T C B G D s h r a b := by
  have aux {K X : Map3} {L t : ℝ} (test : PhysicalTest T K X L E 0 t)
      (pl : 0 < L) (pt : 0 < t) : PhysicalTest T K X L G 0 t := by
    intro U du F af per
    apply (test U du F af per).trans
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_right eg (bulk_first_le af.contDiff pt.le).1) _) pl.le
  refine ⟨p.mass,p.dual,aux p.inside pc ps,aux p.localTest pb ph,?_⟩
  intro U du F af per
  exact (p.full U du F af per).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right eg (bulk_first_le af.contDiff pr.le).1) pc.le) _)

end ClockFace
end Persist

end PlasmaLean.Circular.Construction.Flow
