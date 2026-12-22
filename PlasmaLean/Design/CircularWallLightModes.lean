/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallComplexAction
public import PlasmaLean.Design.CircularWallWaveForm
public import PlasmaLean.Design.CircularWallSpeedForm

/-! # Finite clock tests with arbitrarily small vacuum cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

namespace CurvedFace

def LightOn (i : CurvedFace) (V : Set Space) (ε : ℝ) (G : Plane → ℂ) :=
  ∀ D ⊆ V, IsCompact D → ∀ (v : ShellL2 D) (L : ℝ), 0 < L →
    ∀ Φ : ℝ → Space ≃ₜ Space, SmoothPath Φ → i.Action D v (L • i.Y) Φ →
    ‖i.observe Φ G‖^2 ≤ ε * normalizeCost L (‖v‖^2)

theorem LightOn.mono {i : CurvedFace} {V W : Set Space} {ε : ℝ} {G : Plane → ℂ}
    (a : i.LightOn V ε G) (sub : W ⊆ V) : i.LightOn W ε G :=
  fun D h => a D (h.trans sub)

theorem light_test (i : CurvedFace) {G : Plane → ℂ} (g : i.Detects G) {ε : ℝ} (pe : 0 < ε) :
    ∃ V : Set Space, IsOpen V ∧ range i.toTestFace.map ⊆ V ∧ i.LightOn V ε G := by
  obtain ⟨A,B,a,b,e⟩ := g
  let c := ((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  have pd : 0 < ε / (2*c) := by positivity
  obtain ⟨V,ov,sv,av⟩ := i.small_action a pd
  obtain ⟨W,ow,sw,bw⟩ := i.small_action b pd
  refine ⟨V ∩ W,ov.inter ow,subset_inter sv sw,?_⟩
  intro D hd cp v L pl Φ m act
  have x := av D (hd.trans inter_subset_left) cp v _ _ act
  have y := bw D (hd.trans inter_subset_right) cp v _ _ act
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pl)
  rw [i.complex_action m a b e L]
  apply (mul_le_mul_of_nonneg_left (add_le_add x y) (sq_nonneg c)).trans
  change c^2 * (‖v‖^2 * (ε / (2*c)) + ‖v‖^2 * (ε / (2*c))) ≤ L^2 * (ε * (c * ‖v‖^2 / L^2))
  exact le_of_eq (by field_simp; ring)

def waveTest (i : CurvedFace) (k : FaceMode) :=
  faceDir (fun q => i.speed q • (i.ω,1)) (faceWave k)

theorem light_modes (i : CurvedFace) {ε : ℝ} (pe : 0 < ε) (S : Finset FaceMode) :
    ∃ V : Set Space, IsOpen V ∧ range i.toTestFace.map ⊆ V ∧
      i.LightOn V ε (fun q => (i.speed q : ℂ)) ∧ ∀ k ∈ S, i.LightOn V ε (i.waveTest k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨V,op,sub,t⟩ := i.light_test i.speed_form pe
    exact ⟨V,op,sub,t,by simp⟩
  | @insert k S _ ih =>
    obtain ⟨V,op,sub,t,r⟩ := ih
    obtain ⟨W,ow,sw,g⟩ := i.light_test (i.wave_form k) pe
    refine ⟨V ∩ W,op.inter ow,subset_inter sub sw,t.mono inter_subset_left,?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|h
    · exact g.mono inter_subset_right
    exact (r l h).mono inter_subset_left

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
