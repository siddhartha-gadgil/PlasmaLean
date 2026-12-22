/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAnnulusBound
public import PlasmaLean.Design.CircularWallAnnulusLocal

/-! # Wider collar estimates with an individual loss for each test -/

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

open PhaseData
namespace CurvedFace

theorem annulus_cross (j : CurvedFace) (oj : j.Outward (core j.R j.z)) :
    ∃ (V : Set Space) (C r : ℝ), IsOpen V ∧ range j.toTestFace.map ⊆ V ∧ 0 < C ∧ 0 < r ∧
    ∀ i : CurvedFace, range j.toTestFace.map ⊆ closure (middleDomain j i) →
      range i.toTestFace.map ⊆ closure (middleDomain j i) → closure (middleDomain j i) ⊆ V →
    ∃ b : ClockFace.Loss, ∀ (Φ : ℝ → Space ≃ₜ Space) (L E : ℝ), AnnulusMotion j i Φ L E →
      j.CrossTest Φ C E r (massAt i Φ) b := by
  obtain ⟨d,B,pd,pb,probe⟩ := j.probe_cost
  obtain ⟨a,pa,side⟩ := oj
  let r := min (a/2) (d/2)
  have pr : 0 < r := lt_min (half_pos pa) (half_pos pd)
  let V := interior (j.tube '' (Ioo (-r) r ×ˢ univ))
  let c := 2*((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  refine ⟨V,c*(B+B),r,isOpen_interior,?_,by positivity,pr,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (j.tube_neighbourhood pr q)
  intro i sub far near
  have cover : middleDomain j i ⊆ j.tube '' cutBox r := by
    intro x hx
    obtain ⟨⟨t,q⟩,⟨ht,_⟩,e⟩ := interior_subset (near (subset_closure hx))
    change t ∈ Ioo (-r) r at ht
    have p : 0 ≤ t := by
      by_contra! neg
      have z := (side (-t) ⟨neg_pos.mpr neg,(neg_lt.mp ht.1).trans
        ((min_le_left _ _).trans_lt (half_lt_self pa))⟩ q).1
      rw [neg_neg,e] at z
      exact hx.2 z
    obtain ⟨u,hu,eq⟩ := j.tube_cell t q
    exact ⟨(t,u),⟨⟨p,ht.2.le⟩,hu⟩,eq.trans e⟩
  let W : Plane → Plane := fun q => j.speed q • (j.ω,1)
  have aux (F : ℝ → Plane → ℂ) : ∃ M : ℝ,
      AnalyticOnNhd ℝ (Function.uncurry F) univ → (∀ t, FacePeriodic (F t)) →
      ∀ (Φ : ℝ → Space ≃ₜ Space) (L E : ℝ), AnnulusMotion j i Φ L E →
      ‖j.observe Φ (faceDir W (F 0))‖^2 ≤ c*(B+B) * (E * (∫ t in (0:ℝ)..r, cylinderFirst F t)) +
        M * massAt i Φ := by
    by_cases good : AnalyticOnNhd ℝ (Function.uncurry F) univ ∧ ∀ t, FacePeriodic (F t)
    swap
    · exact ⟨0,fun x y => (good ⟨x,y⟩).elim⟩
    have get := probe r pr ((min_le_right _ _).trans_lt (half_lt_self pd))
      _ cover F good.1.contDiff good.2
    obtain ⟨A,ta,ea,xa⟩ := get Complex.reCLM
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa using Complex.abs_re_le_norm z))
    obtain ⟨G,tg,eg,xg⟩ := get Complex.imCLM
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa using Complex.abs_im_le_norm z))
    have match' (q) : faceDir W (F 0) q =
        (inner ℝ (j.Y (j.toTestFace.map q)) (A (j.toTestFace.map q)) : ℝ) +
        (inner ℝ (j.Y (j.toTestFace.map q)) (G (j.toTestFace.map q)) : ℝ) * Complex.I := by
      rw [← j.vel q,ea,eg]
      exact (Complex.re_add_im _).symm
    obtain ⟨M,_,bound⟩ := j.annulus_bound i (test_restrict ta _) (test_restrict tg _) sub far match'
    refine ⟨M,?_⟩
    intro _ _ Φ L E m
    apply (bound Φ L E m).trans
    apply add_le_add_left
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add xa xg) pc.le) m.nonneg)
    exact le_of_eq (by ring)
  choose b hb using aux
  refine ⟨b,?_⟩
  intro Φ L E m U du F af per
  have eq : U = W := funext fun q => j.emb.immersion q ((du q).trans (j.vel q).symm)
  rw [eq]
  exact hb F af per Φ L E m

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
