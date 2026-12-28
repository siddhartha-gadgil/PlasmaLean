/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellTest

/-! # Real spatial weak identity for a local Maxwell solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {v d w g : ℝ → MaxwellGroup.State} {t : ℝ}
    {b : ℝ × Space → MaxwellGroup.Fiber}

theorem Moving.real_integrated (a : Moving v d w) (u : MaxwellGroup.State)
    (i : IntervalIntegrable g volume 0 t) :
    (inner ℂ (forced u g t) (v t)).re - (inner ℂ u (v 0)).re =
      ∫ s in (0:ℝ)..t, (inner ℂ (forced u g s) (d s - w s) + inner ℂ (g s) (v s)).re := by
  have z : AbsolutelyContinuousOnInterval
      (fun s => (inner ℂ (forced u g s) (v s)).re) 0 t :=
    (a.pairing_ac u i).comp_of_contDiffAt (φ := Complex.reCLM)
      (fun _ _ => Complex.reCLM.contDiff.contDiffAt)
  have m : (∫ s in (0:ℝ)..t, (inner ℂ (forced u g s) (d s - w s) + inner ℂ (g s) (v s)).re) =
      (inner ℂ (forced u g t) (v t)).re - (inner ℂ (forced u g 0) (v 0)).re := by
    apply z.integral_eq_sub_of_ae_hasDerivAt
    filter_upwards [(back_int i).ae_hasDerivAt_integral] with s hs mem
    have y := ((hs (uIoc_subset_uIcc mem) 0 left_mem_uIcc).const_add u).inner ℂ
      (moving_derivative (a.time s) (a.graph s))
    simp only [forced,MaxwellGroup.pairing]
    rw [(MaxwellGroup.free (-s)).inner_map_map] at y
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s y
  rw [MaxwellGroup.initial] at m
  exact m.symm

def point (b : ℝ × Space → MaxwellGroup.Fiber) (s : ℝ) (x : Space)
    (u j : MaxwellGroup.Fiber) : ℝ :=
  (inner ℂ u (dt b (s,x) - rot b (s,x)) + inner ℂ j (b (s,x))).re

theorem real_pair (u : MaxwellGroup.State) (a : Realizes v b) (s : ℝ) :
    (inner ℂ u (v s)).re = ∫ x, (inner ℂ (u x) (b (s,x))).re := by
  rw [L2.inner_def,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [a s] with x e
  rw [e]
  rfl

theorem point_pair (u j : MaxwellGroup.State)
    (a : Realizes v b) (f : Realizes d (dt b)) (l : Realizes w (rot b)) (s : ℝ) :
    (inner ℂ u (d s - w s) + inner ℂ j (v s)).re = ∫ x, point b s x (u x) (j x) := by
  have h : Integrable (fun x => inner ℂ (u x) ((d s-w s) x) + inner ℂ (j x) (v s x)) :=
    (L2.integrable_inner _ _).add (L2.integrable_inner _ _)
  rw [L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _),
    ← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm h]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (d s) (w s),a s,f s,l s] with x m e h z
  rw [m,Pi.sub_apply,e,h,z]
  rfl

theorem spatial (p : 0 ≤ t) (u : MaxwellGroup.State)
    (i : IntegrableOn g (Ioc 0 t)) (c : ContDiff ℝ 1 b) (k : HasCompactSupport b) :
    (∫ x, (inner ℂ ((forced u g t) x) (b (t,x))).re) -
      (∫ x, (inner ℂ (u x) (b (0,x))).re) =
      ∫ s in Ioc 0 t, ∫ x, point b s x (forced u g s x) (g s x) := by
  obtain ⟨v,d,w,h,a,f,l⟩ := moving c k
  rw [← real_pair _ a,← real_pair _ a,h.real_integrated u
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr i),intervalIntegral.integral_of_le p]
  apply integral_congr_ae
  filter_upwards with s
  exact point_pair _ _ a f l s

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
