/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPeriodicEikonal

/-! # Attainment of the largest toroidal increment by compactness -/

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

def Allowed (A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)) (m : ℝ) : Prop :=
  ∃ F, Dominated A F ∧ (∀ x t, F (x+2*π,t) = F (x,t)) ∧
    (∀ x t, F (x,t+2*π) = F (x,t)+m)

def criticalPeriod (A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)) : ℝ :=
  sSup {m | Allowed A m}

theorem critical_attained (ca : Continuous A)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t))
    {m : ℝ} (seed : Allowed A m) : IsGreatest {l | Allowed A l} (criticalPeriod A) := by
  obtain ⟨M,b⟩ := bounded_metric ca px pt
  let V := {l | Allowed A l}
  have ne : V.Nonempty := ⟨m,seed⟩
  have ub : BddAbove V := by
    refine ⟨M * ‖((0,2*π) : ℝ × ℝ)‖,?_⟩
    rintro l ⟨F,h,_,ft⟩
    have e := h.bound b (0,0) (0,0+2*π)
    rw [ft,add_sub_cancel_left,zero_add,show ((0,0) : ℝ × ℝ) = 0 by rfl,sub_zero] at e
    exact e
  refine ⟨?_,fun _ hl => le_csSup ub hl⟩
  obtain ⟨u,_,hu,mem⟩ := exists_seq_tendsto_sSup ne ub
  change ∀ n, ∃ F, Dominated A F ∧ (∀ x t, F (x+2*π,t) = F (x,t)) ∧
    (∀ x t, F (x,t+2*π) = F (x,t)+u n) at mem
  choose F hf fx ft using mem
  let f := Ultrafilter.of (atTop : Filter ℕ)
  let G := fun (q : ℝ × ℝ) (n : ℕ) => F n q - F n 0
  have lim (q : ℝ × ℝ) : ∃ a, Tendsto (G q) (f : Filter ℕ) (𝓝 a) := by
    have incl : (Ultrafilter.map (G q) f : Filter ℝ) ≤
        𝓟 (Icc (-(M * ‖q‖)) (M * ‖q‖)) := by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      apply Eventually.of_forall
      intro n
      have lo := (hf n).bound b q 0
      have hi := (hf n).bound b 0 q
      rw [zero_sub,norm_neg] at lo
      rw [sub_zero] at hi
      exact ⟨by change -(M * ‖q‖) ≤ F n q - F n 0; linarith,hi⟩
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds _ incl
    rw [Ultrafilter.coe_map] at ha
    exact ⟨a,ha⟩
  choose L hL using lim
  refine ⟨L,?_,?_,?_⟩
  · intro x y c le
    apply le_of_tendsto ((hL y).sub (hL x))
    exact Eventually.of_forall fun n => by simpa [G] using hf n x y c le
  · intro x t
    apply tendsto_nhds_unique (hL (x+2*π,t))
    exact (hL (x,t)).congr' (Eventually.of_forall fun n => by simp [G,fx])
  · intro x t
    apply tendsto_nhds_unique (hL (x,t+2*π))
    apply ((hL (x,t)).add (hu.mono_left (Ultrafilter.of_le _))).congr'
    exact Eventually.of_forall fun n => by simp only [G,ft]; ring

end PlasmaLean.Circular.Construction.Flow
