/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLoopJumps

/-! # Semiconcavity on each pressure torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}


variable {p : Poly} {U z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem IrrationalTorus.pressure_quadratic (h : IrrationalTorus p U z ι) (hh : IsHarmonic p)
    {t : ℝ} (ht : 0 ≤ t) :
    let K := torusMap U z
    let B := target p ∘ K
    let A := pressureMetric K B t
    ∃ D : ℝ, 0 < D ∧ ∀ {m F}, PeriodLift A m F → ViscosityEikonal A F → QuadraticUpper F D := by
  intro K B A
  have emb := h.2.2.2.2.1
  have b := h.seed_form hh
  obtain ⟨a,M,pa,pm,bounds⟩ := h.seed_norm_bounds hh
  have pos (q) : 0 < ‖B q‖ := pa.trans_le (bounds q).1
  obtain ⟨c,C,cp,Cp,metric⟩ := pressure_metric_bounds_on t ht emb b (fun q => norm_pos_iff.mp (pos q))
  obtain ⟨bd,lip⟩ := metric t ⟨ht,le_rfl⟩
  obtain ⟨_,px,pt,_⟩ := pressureMetric_regular emb b ht
  obtain ⟨_,tor,_,_,_,_,_,ck,_⟩ := h
  have vb : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have cb : ContDiff ℝ 2 B := by
    rw [contDiff_iff_contDiffAt]
    intro q
    have mem : K q ∈ domain := by
      change 0 < (torusMap U z q) 0 ^ 2 + (torusMap U z q) 1 ^ 2
      rw [torusMap_axis_dist]
      exact pow_pos ((tor 1 one_pos).R_pos _ _) _
    exact (vb.contDiffOn.contDiffAt (vb.isOpen.mem_nhds mem)).comp q
      (ck.contDiffAt.of_le (by norm_num))
  have cd : ContDiff ℝ 2 (fderiv ℝ K) := ck.fderiv_right (by norm_num)
  have ca : ContDiff ℝ 2 A := by
    have ne (q) : ‖B q‖^2+2*t ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos (pos q))
      (by positivity : 0 ≤ 2*t)).ne'
    exact (((cb.norm_sq ℝ).add (contDiff_const (c := 2*t))).sqrt ne).smul cd
  obtain ⟨H,ph,sec⟩ := metric_second ca px pt
  refine ⟨H+2*C+4*C^2/c+1,by positivity,?_⟩
  intro m G per sol
  exact quadratic_upper sol per cp Cp (fun x v => (bd x v).1) (fun x v => (bd x v).2) lip ph sec

end PlasmaLean.Circular.Construction.Flow
