/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPathPrimitive

/-! # A pointwise pressure representative with a primitive on all paths -/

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


variable {U z : ℝ → ℝ → ℝ} {m t : ℝ} {K B : ℝ × ℝ → Space} {O : Space → Space}

/-- The representative is only specified on the image of K. -/
def SelectedTrace (K B : ℝ × ℝ → Space) (t : ℝ) (F : ℝ × ℝ → ℝ) (O : Space → Space) : Prop :=
  PathPrimitive K O F ∧ ∀ q, O (K q) ∈ range (fderiv ℝ K q) ∧
    ‖O (K q)‖^2 = ‖B q‖^2 + 2*t ∧
    (∃ P : ℝ × ℝ →L[ℝ] ℝ, Reachable F q P ∧ O (K q) = surfaceGrad K P q) ∧
    (DifferentiableAt ℝ F q → O (K q) = surfaceGrad K F q ∧ ContinuousAt (O ∘ K) q)

private theorem continuous_selection (ck : Continuous (fderiv ℝ K))
    (hi : ∀ q, Function.Injective (fderiv ℝ K q))
    (sel : ∀ q, ∃ P : ℝ × ℝ →L[ℝ] ℝ, Reachable F q P ∧ O (K q) = surfaceGrad K P q)
    (cont : ContinuousOn (surfaceGrad K F) {q | DifferentiableAt ℝ F q})
    (df : DifferentiableAt ℝ F q) (eq : O (K q) = surfaceGrad K F q) :
    ContinuousAt (O ∘ K) q := by
  rw [Metric.continuousAt_iff]
  intro ε pe
  obtain ⟨δ,pδ,b⟩ := Metric.continuousWithinAt_iff.mp (cont q df) (ε/2) (half_pos pe)
  refine ⟨δ,pδ,?_⟩
  intro y hy
  obtain ⟨J,⟨x,dx,tx,dp⟩,e⟩ := sel y
  rw [Function.comp_apply,Function.comp_apply,e,eq]
  refine lt_of_le_of_lt (le_of_tendsto
    ((surfaceGrad_limit tx dp ck (hi y)).dist tendsto_const_nhds) ?_) (half_lt_self pe)
  filter_upwards [tx.eventually (Metric.isOpen_ball.mem_nhds (show y ∈ Metric.ball q δ from hy))]
    with n hn
  exact (b (dx n) hn).le

theorem TraceForm.select (b : TraceForm (torusMap U z) B 1 m) (emb : EmbeddedTorus U z)
    (nz : ∀ q, B q ≠ 0) (ht : 0 ≤ t) (lf : LipschitzWith L F)
    (per : PeriodLift (pressureMetric (torusMap U z) B t)
      (criticalPeriod (pressureMetric (torusMap U z) B t)) F)
    (sol : ViscosityEikonal (pressureMetric (torusMap U z) B t) F)
    (law : ∀ x, DifferentiableAt ℝ F x →
      ‖surfaceGrad (torusMap U z) F x‖^2 = ‖B x‖^2 + 2*t) :
    ∃ O, SelectedTrace (torusMap U z) B t F O := by
  let K := torusMap U z
  have ck := emb.contDiff_torusMap.continuous_fderiv (by norm_num)
  obtain ⟨c,C,cp,Cp,metric⟩ := pressure_metric_bounds_on t ht emb b nz
  obtain ⟨bd,lip⟩ := metric t ⟨ht,le_rfl⟩
  obtain ⟨D,R,pd,pr,h⟩ := second_bound sol per.1 cp Cp
    (fun q v => (bd q v).1) (fun q v => (bd q v).2) lip
  obtain ⟨Y,yx,yt,sel⟩ := selected_gradient ck emb.immersion b.1.continuous
    (fun x u => by simpa using emb.torusMap_add_θ (x,u))
    (fun x u => by simpa using emb.torusMap_add_φ (x,u)) lf per.2.1 per.2.2 law
  obtain ⟨O,tr⟩ := ambient_trace emb yx yt
  have s (q) : ∃ P : ℝ × ℝ →L[ℝ] ℝ, Reachable F q P ∧ O (K q) = surfaceGrad K P q := by
    obtain ⟨J,r,e,_⟩ := sel q
    exact ⟨J,r,(tr q).trans e⟩
  refine ⟨O,selected_path (emb.contDiff_torusMap.differentiable (by norm_num))
    emb.immersion h pd pr lf s,?_⟩
  intro x
  obtain ⟨J,r,e,bal⟩ := sel x
  refine ⟨by rw [tr,e]; exact (surfaceGrad_spec (emb.immersion x)).1,by rw [tr,bal],s x,?_⟩
  intro df
  have eq : O (K x) = surfaceGrad K F x := by
    rw [show O (K x) = _ from tr x,e]
    unfold surfaceGrad
    rw [J.hasFDerivAt.fderiv,r.eq_fderiv h pd pr lf df]
  have cont := surfaceGrad_continuousOn ck (h.continuousOn pd pr lf) emb.immersion
  exact ⟨eq,continuous_selection ck emb.immersion s cont df eq⟩

end PlasmaLean.Circular.Construction.Flow
