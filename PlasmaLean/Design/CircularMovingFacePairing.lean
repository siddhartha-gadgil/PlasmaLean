/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFace
public import PlasmaLean.Design.CircularStackPairing

/-! # Physical surface pairings for straightened traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

/-- Pairing with a field response, before the scalar pressure normalization. -/
def pressureResponse (g : Label) (B : Space → Space) : ℝ :=
  ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
    i.area (x,y) * g (x,y) * ⟪B (i.toTestFace.map (x,y)),i.Y (i.toTestFace.map (x,y))⟫

theorem response_pull (g : Label) (B : Space → Space) :
    i.pressureResponse g B =
      ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
        (i.fluxWeight*g) (x,y) * torusForm B i.R i.z (x,y) (i.ω,1) := by
  have eq (q : Plane) :
      i.area q * g q * ⟪B (i.toTestFace.map q),i.Y (i.toTestFace.map q)⟫ =
      (i.fluxWeight*g) q * torusForm B i.R i.z q (i.ω,1) := by
    rw [← i.vel q,map_smul,real_inner_smul_right]
    change _ = i.speed q * i.area q * g q *
      ⟪B (i.toTestFace.map q),fderiv ℝ i.toTestFace.map q (i.ω,1)⟫
    ring
  unfold pressureResponse
  simp_rw [eq]

theorem response_longitude (g v : Label) (B : Space → Space)
    (pull : ∀ q, torusForm B i.R i.z q = longitudeControl v q) :
    (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
      (i.fluxWeight*g) (x,y) * longitudeControl v (x,y) (i.ω,1)) = i.pressureResponse g B := by
  rw [i.response_pull]
  simp_rw [pull]

theorem response_test (g u : Label) (B : Space → Space)
    (pull : ∀ q, torusForm B i.R i.z q = fderiv ℝ u q) :
    (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
      (i.fluxWeight*g) (x,y) * fderiv ℝ u (x,y) (i.ω,1)) = i.pressureResponse g B := by
  rw [i.response_pull]
  simp_rw [pull]

theorem response_link (g v : Label) (μ : ℝ) (B : Space → Space)
    (pull : ∀ q, torusForm B i.R i.z q = torusForm (linkField μ 1) i.R i.z q + fderiv ℝ v q) :
    (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
      (i.fluxWeight*g) (x,y) * (torusForm (linkField μ 1) i.R i.z (x,y) (i.ω,1) +
        fderiv ℝ v (x,y) (i.ω,1))) = i.pressureResponse g B := by
  rw [i.response_pull]
  simp_rw [pull,add_apply]

theorem pull_gradient (φ : Space → ℝ)
    (d : ∀ p ∈ range i.toTestFace.map, DifferentiableAt ℝ φ p) (q : Plane) :
    torusForm (gradient φ) i.R i.z q = fderiv ℝ (φ ∘ i.toTestFace.map) q := by
  rw [fderiv_comp q (d _ (mem_range_self q)) (i.ak q trivial).differentiableAt]
  apply ContinuousLinearMap.ext
  intro v
  change ⟪gradient φ (i.toTestFace.map q),fderiv ℝ i.toTestFace.map q v⟫ =
    fderiv ℝ φ (i.toTestFace.map q) (fderiv ℝ i.toTestFace.map q v)
  exact inner_gradient_left

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
