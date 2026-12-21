/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureTrace
public import PlasmaLean.Design.CircularCurrent
public import PlasmaLean.Theory.Fields.VacuumBoozerTorus

/-! # Periods of the potential of the circular field on a magnetic torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

theorem IrrationalTorus.trace_potential {p : Poly} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (h : IrrationalTorus p R z ι) :
    let K := torusMap R z
    ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ 2 G ∧
      (∀ x t, G (x+2*π,t) = G (x,t)) ∧ (∀ x t, G (x,t+2*π) = G (x,t)+4*π) ∧
      ∀ q v, ⟪target p (K q), fderiv ℝ K q v⟫ = fderiv ℝ G q v := by
  intro K
  obtain ⟨_,tor,_,_,_,_,_,ck,_⟩ := h
  have tp := (tor 1 one_pos).periodicTorus
  have kx (x t : ℝ) : K (x+2*π,t) = K (x,t) := by
    simpa [K,Prod.mk_add_mk] using tp.torusMap_add_θ (x,t)
  have kt (x t : ℝ) : K (x,t+2*π) = K (x,t) := by
    simpa [K,Prod.mk_add_mk] using tp.torusMap_add_φ (x,t)
  have c : ContDiff ℝ 2 K := ck.of_le (by norm_num)
  refine ⟨fun q => 2*q.2 + value p (K q), ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul contDiff_snd).add
      (((potential_smooth p).of_le (by simp)).comp c)
  · intro x t
    simp only [kx]
  · intro x t
    simp only [kt]
    ring
  intro q v
  have dk := (c.differentiable (by norm_num) q).hasFDerivAt
  have dot : ⟪toroidal (K q), fderiv ℝ K q v⟫ = v.2 := by
    let r : ℝ → ℝ × ℝ := fun t => q + t • v
    have r0 : r 0 = q := by simp [r]
    have dr : HasDerivAt r v 0 := by
      simpa [r] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q)
    have dk' : HasFDerivAt K (fderiv ℝ K q) (r 0) := r0.symm ▸ dk
    have d := VacuumBoozer.inner_toroidal_of_hasDerivAt
      (ρ := fun t => R (r t).1 (r t).2) (ϕ := fun t => (r t).2)
      (ζ := fun t => z (r t).1 (r t).2)
      (dk'.comp_hasDerivAt 0 dr) dr.snd ((tor 1 one_pos).R_pos _ _)
    rw [r0] at d
    exact d
  have dp : HasFDerivAt (value p) (innerSL ℝ (PolynomialField.field p (K q))) (K q) := by
    simpa using scaled_potential p 1 (K q)
  have d := ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul 2).add (dp.comp q dk)
  rw [show (fun x : ℝ × ℝ => 2*x.2 + value p (K x)) =
    ((fun x : ℝ × ℝ => 2*x.2) + value p ∘ K) from rfl, d.fderiv]
  change ⟪(2:ℝ) • toroidal (K q) + PolynomialField.field p (K q), _⟫ =
    2 * v.2 + ⟪PolynomialField.field p (K q), fderiv ℝ K q v⟫
  rw [inner_add_left, real_inner_smul_left, dot]

end PlasmaLean.Circular.Construction.Flow
