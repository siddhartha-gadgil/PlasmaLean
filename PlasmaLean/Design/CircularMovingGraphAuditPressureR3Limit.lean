/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Iteration

/-! # Local uniform convergence of the full labels and their derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {s B : ℝ} {g l : Labels} {z : Angles}

theorem Change.symm (h : Change s g l B) : Change s l g B :=
  ⟨(dist_comm _ _).trans_le h.first,(dist_comm _ _).trans_le h.second,
   fun _ hz => (dist_comm _ _).trans_le (h.state _ hz),
   fun _ hz => (dist_comm _ _).trans_le (h.potential _ hz)⟩

theorem Change.full (h : Change s g l B) (m : z ∈ strip s) :
    dist (g.W z) (l.W z) ≤ (1+‖z.1‖+‖z.2‖)*B := by
  have r : g.W z - l.W z = wp g z - wp l z + (g.b-l.b)*z.1 + (g.c-l.c)*z.2 := by
    unfold wp
    ring
  have b := h.first
  have c := h.second
  have u := h.potential _ m
  rw [dist_eq_norm] at b c u ⊢
  rw [r]
  have a := (norm_mul_le _ z.1).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  have e := (norm_mul_le _ z.2).trans (mul_le_mul_of_nonneg_right c (norm_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add u a)) e).trans_eq ?_)
  ring

namespace Start
variable {d : Course} {H : Hamiltonian}
variable (a : Start d H g)
include a

theorem steps :
    ComplexSteps (d.s/2) (fun n => (path H d.ω g n).X) ∧
    ComplexSteps (d.s/2) (fun n => (path H d.ω g n).W) := by
  have bd (i : ℕ) {z : Angles} (hz : z ∈ strip (d.s/2)) :=
    (a.increment i).symm.state z hz
  simp only [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at bd
  have su := d.summable.mul_left 2
  constructor
  · refine ⟨_,su,fun i z hz =>
      ((a.stage i).smooth.x z (smaller (d.floor i) hz)).differentiableAt (by norm_num),?_,?_⟩
    · intro z hz
      refine ⟨1/2,fun i => ?_⟩
      rw [dist_eq_norm,← mul_assoc]
      simpa using! (bd i hz).1
    · intro i z hz
      rw [dist_eq_norm]
      exact complex_axes_bound (D := fderiv ℂ (path H d.ω g i).X z -
        fderiv ℂ (path H d.ω g (i+1)).X z) (bd i hz).2.2.1 (bd i hz).2.1
  · refine ⟨_,su,fun i z hz =>
      ((a.stage i).smooth.w z (smaller (d.floor i) hz)).differentiableAt (by norm_num),?_,?_⟩
    · intro z hz
      refine ⟨(1+‖z.1‖+‖z.2‖)/2,fun i => ?_⟩
      exact ((a.increment i).symm.full hz).trans_eq (by ring)
    · intro i z hz
      rw [dist_eq_norm]
      exact complex_axes_bound (D := fderiv ℂ (path H d.ω g i).W z -
        fderiv ℂ (path H d.ω g (i+1)).W z) (bd i hz).2.2.2.2 (bd i hz).2.2.2.1

end Start

theorem seq_limit {f : ℕ → ℂ} {u : ℕ → ℝ} (su : Summable u)
    (a : ∀ n, dist (f n) (f (n+1)) ≤ u n) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) :=
  (cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun _ => dist_nonneg) a su)).tendsto_limUnder

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
