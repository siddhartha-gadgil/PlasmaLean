/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltMeridian
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonic

/-! # Joint continuity along rotated momenta -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open AngleTest Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic

namespace Lap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Space → ℝ} {K : Set E} {L ρ α : ℝ}


theorem joint {G : E → ℝ → ℝ} {z : E × ℝ} {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ (n+1) (Function.uncurry G) z) :
    ContDiffAt ℝ n (fun p : E × ℝ => deriv (G p.1) p.2) z := by
  have a : ContDiffAt ℝ (n+1)
      (Function.uncurry (fun p : E × ℝ => G p.1)) (z,z.2) :=
    ContDiffAt.comp (g:=Function.uncurry G) (z,z.2) h (show ContDiffAt ℝ (n+1)
      (fun q : (E × ℝ) × ℝ => (q.1.1,q.2)) (z,z.2) by fun_prop)
  exact (a.fderiv contDiffAt_snd le_rfl).clm_apply contDiffAt_const

def turns (F : E → Space → ℝ) (j : Fin 3) (a : E × Space) (t : ℝ) :=
  curve (F a.1) j a.2 t

theorem rotated
    (d : ∀ e ∈ K, ∀ p : Space, ‖p‖ ∈ Icc ρ L → ContDiffAt ℝ 2 (Function.uncurry F) (e,p))
    (j : Fin 3) {a : E × Space} (k : a.1 ∈ K) (l : ‖a.2‖ ∈ Icc ρ L) (t : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (turns F j)) (a,t) := by
  let rot := fun p : (E × Space) × ℝ => (p.1.1, AngleTest.orbit j p.1.2 p.2)
  have e : ‖AngleTest.orbit j a.2 t‖ = ‖a.2‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Bath.turn_norm_sq t (j,true) a.2)
  have r : ContDiff ℝ 2 rot :=
    (contDiff_fst.comp contDiff_fst).prodMk (((orbit_smooth j).of_le (by simp :
      (2:WithTop ℕ∞) ≤ (∞:WithTop ℕ∞))).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  have ar := d a.1 k (AngleTest.orbit j a.2 t) (by rw [e]; exact l)
  exact ContDiffAt.comp (f:=rot) (g:=Function.uncurry F) (a,t) ar r.contDiffAt

theorem twice
    (d : ∀ e ∈ K, ∀ p : Space, ‖p‖ ∈ Icc ρ L → ContDiffAt ℝ 2 (Function.uncurry F) (e,p))
    (j : Fin 3) {a : E × Space} (k : a.1 ∈ K) (l : ‖a.2‖ ∈ Icc ρ L) :
    ContDiff ℝ 2 (turns F j a) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  exact (rotated d j k l t).comp _ (contDiffAt_const.prodMk contDiffAt_id)

theorem joint_second
    (d : ∀ e ∈ K, ∀ p : Space, ‖p‖ ∈ Icc ρ L → ContDiffAt ℝ 2 (Function.uncurry F) (e,p))
    (j : Fin 3) {a : E × Space} (k : a.1 ∈ K) (l : ‖a.2‖ ∈ Icc ρ L) (t : ℝ) :
    ContinuousAt (fun z : (E × Space) × ℝ => deriv (deriv (turns F j z.1)) z.2) (a,t) :=
  (joint (n:=0) (G:=fun b => deriv (turns F j b))
    (joint (n:=1) (G:=turns F j) (rotated d j k l t))).continuousAt

end Lap

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
