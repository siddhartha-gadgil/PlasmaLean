/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistNear

/-! # Uniform C¹ proximity of vacuum fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open Vacuum



def fields (B₀ : Space → Space) (V : Set Space) : Filter (Space → Space) where
  sets := {S | ∃ δ : ℝ, 0 < δ ∧ ∀ B : Space → Space, VacuumField V B →
    (∀ x ∈ V, dist (B x) (B₀ x) < δ ∧ dist (fderiv ℝ B x) (fderiv ℝ B₀ x) < δ) → B ∈ S}
  univ_sets := ⟨1,one_pos,fun B _ _ => mem_univ B⟩
  sets_of_superset := by
    rintro S T ⟨δ,p,h⟩ sub
    exact ⟨δ,p,fun B v b => sub (h B v b)⟩
  inter_sets := by
    rintro S T ⟨δ,p,h⟩ ⟨ε,q,k⟩
    refine ⟨min δ ε,lt_min p q,fun B v b => ⟨h B v ?_,k B v ?_⟩⟩
    · exact fun x hx => ⟨(lt_min_iff.mp (b x hx).1).1,(lt_min_iff.mp (b x hx).2).1⟩
    · exact fun x hx => ⟨(lt_min_iff.mp (b x hx).1).2,(lt_min_iff.mp (b x hx).2).2⟩

variable {B₀ : Space → Space} {V : Set Space}

theorem fields_mem {P : (Space → Space) → Prop} (h : ∀ᶠ B in fields B₀ V, P B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Space → Space, VacuumField V B →
      (∀ x ∈ V, dist (B x) (B₀ x) < δ ∧ dist (fderiv ℝ B x) (fderiv ℝ B₀ x) < δ) → P B := h

theorem fields_vac : ∀ᶠ B in fields B₀ V, VacuumField V (id B) :=
  ⟨1,one_pos,fun _ v _ => v⟩

theorem fields_val : TendstoUniformlyOn id B₀ (fields B₀ V) V := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε p
  exact ⟨ε,p,fun B _ b x hx => (dist_comm (B x) (B₀ x)) ▸ (b x hx).1⟩

theorem fields_der :
    TendstoUniformlyOn (fun B => fderiv ℝ (id B)) (fderiv ℝ B₀) (fields B₀ V) V := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε p
  exact ⟨ε,p,fun B _ b x hx =>
    (dist_comm (fderiv ℝ B x) (fderiv ℝ B₀ x)) ▸ (b x hx).2⟩

end PlasmaLean.Circular.Construction.Flow.Persist
