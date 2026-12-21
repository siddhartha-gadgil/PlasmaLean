/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureAE
public import PlasmaLean.Design.CircularLocalDomination

/-! # A critical point common to all dominated lifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F H : ℝ × ℝ → ℝ}
variable {S : Set (ℝ × ℝ)}


variable {q : ℝ × ℝ} {m δ : ℝ}

def PeriodLift (A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space) (m : ℝ) (F : ℝ × ℝ → ℝ) : Prop :=
  Dominated A F ∧ (∀ x t, F (x+2*π,t) = F (x,t)) ∧ (∀ x t, F (x,t+2*π) = F (x,t)+m)

def Slack (A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space) (F : ℝ × ℝ → ℝ) (δ : ℝ) (q : ℝ × ℝ) : Prop :=
  ∃ U ∈ 𝓝 q, ∀ x ∈ U, ∀ y ∈ U, F y - F x + δ*‖y-x‖ ≤ ‖A x (y-x)‖

theorem Slack.open_set (A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space) (F : ℝ × ℝ → ℝ) (δ : ℝ) :
    IsOpen {q | Slack A F δ q} := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨U,hu,b⟩
  exact mem_of_superset (mem_interior_iff_mem_nhds.mpr hu |> isOpen_interior.mem_nhds)
    (fun x hx => ⟨U,mem_interior_iff_mem_nhds.mp hx,b⟩)

private theorem slack_shift (s : Slack A F δ q) {v : ℝ × ℝ} {c : ℝ}
    (pa : ∀ x, A (x+v) = A x) (pf : ∀ x, F (x+v) = F x + c) :
    Slack A F δ (q+v) := by
  obtain ⟨U,hu,b⟩ := s
  have cv : Continuous (fun x : ℝ × ℝ => x-v) := by fun_prop
  refine ⟨(fun x => x-v) ⁻¹' U,cv.continuousAt.preimage_mem_nhds (by simpa),?_⟩
  intro x hx y hy
  have e := b _ hx _ hy
  have ex := pf (x-v)
  have ey := pf (y-v)
  have ea := pa (x-v)
  rw [sub_add_cancel] at ex ey ea
  dsimp only at e
  rw [sub_sub_sub_cancel_right,← ea] at e
  rw [ex,ey,add_sub_add_right_eq_sub]
  exact e

theorem slack_period (δ : ℝ) {v : ℝ × ℝ} {c : ℝ}
    (pa : ∀ x, A (x+v) = A x) (pf : ∀ x, F (x+v) = F x + c) :
    Function.Periodic (Slack A F δ) v := by
  intro q
  apply propext
  refine ⟨fun h => ?_,fun h => slack_shift h pa pf⟩
  have back : ∀ x, F (x+ -v) = F x + -c := by
    intro x
    have e := pf (x+ -v)
    rw [neg_add_cancel_right] at e
    linarith
  simpa using slack_shift h (v := -v) (fun x => by simpa using (pa (x+ -v)).symm) back

theorem PeriodLift.grid_slack (h : PeriodLift A m F)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t))
    (δ : ℝ) (x t : ℝ) (k n : ℤ) :
    Slack A F δ (x+k • (2*π),t+n • (2*π)) = Slack A F δ (x,t) := by
  have ex := slack_period (A := A) (F := F) δ (v := (2*π,0)) (c := 0)
    (by rintro ⟨u,v⟩; simp [Prod.mk_add_mk,px])
    (by rintro ⟨u,v⟩; simp [Prod.mk_add_mk,h.2.1])
  have et := slack_period (A := A) (F := F) δ (v := (0,2*π)) (c := m)
    (by rintro ⟨u,v⟩; simp [Prod.mk_add_mk,pt])
    (by rintro ⟨u,v⟩; simp [Prod.mk_add_mk,h.2.2])
  simpa [Prod.mk_add_mk,Prod.smul_mk] using
    ((ex.zsmul k) ((x,t)+n • (0,2*π))).trans ((et.zsmul n) (x,t))

end PlasmaLean.Circular.Construction.Flow
