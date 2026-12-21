/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPicardEndpoint
public import PlasmaLean.Design.CircularPersistSpeed
public import PlasmaLean.Theory.Fields.QSContinuation

/-! # Analyticity of a perturbed magnetic return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open Vacuum

variable {V : Set Space} {B : Space → Space}

theorem speed_analytic {p : ℝ × Plane} (vac : VacuumField V B) (mem : point p ∈ V)
    (pos : 0 < angular p.1 (B (point p))) :
    AnalyticAt ℝ (Function.uncurry (speedOf B)) p := by
  have hc : ContDiffAt ℝ ⊤ point p := by unfold point position circle; fun_prop
  have hf : ContDiffAt ℝ ⊤ (B ∘ point) p :=
    (vac.analyticOnNhd _ mem).contDiffAt.comp p hc
  have co (i : Fin 3) := (contDiffAt_piLp 2).mp hf i
  have c : ContDiffAt ℝ ⊤ (fun w : ℝ × Plane => cos w.1) p := by fun_prop
  have s : ContDiffAt ℝ ⊤ (fun w : ℝ × Plane => sin w.1) p := by fun_prop
  have radial := (c.mul (co 0)).add (s.mul (co 1))
  have ang := (s.neg.mul (co 0)).add (c.mul (co 1))
  have hx : ContDiffAt ℝ ⊤ (fun w : ℝ × Plane => 1+w.2.1) p := by fun_prop
  exact (((hx.mul radial).div ang pos.ne').prodMk ((hx.mul (co 2)).div ang pos.ne')).analyticAt

theorem endpoint_analytic {T : ℝ} {g : Plane → Plane} {z₀ : Plane}
    (vac : VacuumField V B) (pt : 0 ≤ T)
    (family : ∀ᶠ z in 𝓝 z₀, ∃ y : ℝ → Plane, y 0 = z ∧ g z = y T ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt y (speedOf B t (y t)) t ∧ point (t,y t) ∈ V ∧
        0 < angular t (B (point (t,y t)))) : AnalyticAt ℝ g z₀ := by
  classical
  rcases pt.eq_or_lt with he|hp
  · subst T
    apply analyticAt_id.congr
    filter_upwards [family] with z hz
    obtain ⟨y,hy,eg,_⟩ := hz
    exact (eg.trans hy).symm
  obtain ⟨S,hs,h⟩ := eventually_iff_exists_mem.mp family
  choose! X hX using h
  have step : ∀ᶠ z in 𝓝 z₀, X z 0 = z ∧ Picard.Tracks (speedOf B) (X z) (-T) T := by
    filter_upwards [hs] with z hz
    refine ⟨(hX z hz).1,fun t ht => ?_⟩
    obtain ⟨dy,mem,pos⟩ := (hX z hz).2.2 t ht
    exact ⟨dy,speed_analytic vac mem pos⟩
  apply (Picard.endpoint ⟨neg_neg_of_pos hp,hp⟩ step).congr
  filter_upwards [hs] with z hz
  exact (hX z hz).2.1.symm

end PlasmaLean.Circular.Construction.Flow.Persist
