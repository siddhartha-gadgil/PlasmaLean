/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedSplit
public import PlasmaLean.Design.CircularMovingGraphRelRetardedSphereShift

/-! # Integration by parts on the retarded sphere -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup MaxwellGroup.Kirchhoff Metric
open scoped RealInnerProductSpace ContDiff

variable {m : Fin 6 → ℝ} {b : Symbol} {k : Space → ℝ} {L C : ℝ} {f : Total}

theorem tangent_parts (pm : ∀ i, 0 < m i) (e : Smooth b)
    (ck : ContDiff ℝ 1 k) (i : Fin 6) (p y : Space) (r : ℝ) :
    (∫ w : Ray, r * fderiv ℝ k (y-r • (w:Space)) (tangent m b i p w) ∂sphereLaw) =
      -∫ w : Ray, k (y-r • (w:Space)) * kappa (tangent m b i p) w ∂sphereLaw := by
  have h : ContDiff ℝ 1 (tangent m b i p) :=
    ((tangent_smooth pm e i).of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).comp
      (contDiff_const.prodMk contDiff_id)
  exact sphere_shifted_parts k ck (fun _ => h.contDiffAt) (orthogonal pm b i p) y r

theorem tangent_kappa (pm : ∀ i, 0 < m i) (e : Smooth b) (i : Fin 6) :
    Continuous (fun z : Space × Ray => kappa (tangent m b i z.1) z.2) :=
  kappa_joint (d:=tangent m b i) fun _ _ => ((tangent_smooth pm e i).of_le (by norm_num)).contDiffAt

theorem tangent_bounds (pm : ∀ i, 0 < m i) (e : Smooth b) (L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i p, ‖p‖ ≤ L → ∀ w : Ray,
      ‖tangent m b i p w‖ ≤ M ∧ |kappa (tangent m b i p) w| ≤ M := by
  have c (i) : Continuous (fun z : Space × Ray =>
      (tangent m b i z.1 z.2,kappa (tangent m b i z.1) z.2)) :=
    ((tangent_smooth pm e i).continuous.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).prodMk (tangent_kappa pm e i)
  choose C h using fun i => ((isCompact_closedBall (0:Space) L).prod
    (isCompact_univ (X:=Ray))).exists_bound_of_continuousOn (c i).continuousOn
  refine ⟨∑ i, |C i|,by positivity,fun i p hp w => ?_⟩
  have l := (h i (p,w) ⟨mem_closedBall_zero_iff.mpr hp,mem_univ _⟩).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f:=fun j => |C j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  exact max_le_iff.mp l

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
