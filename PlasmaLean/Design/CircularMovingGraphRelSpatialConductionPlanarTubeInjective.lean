/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTube

/-! # Injectivity on one angular period throughout a fixed collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial

open Forms PolynomialField Vacuum Design.RationalStellarator Rotation
open scoped NNReal

variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}

private theorem angle_eq {x y : ℝ} (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π))
    {n : ℤ} (eq : y = x + 2*π*n) : x = y := by
  have a : (-1:ℝ) < n := by
    apply (mul_lt_mul_iff_right₀ two_pi_pos).mp
    linarith [hx.2,hy.1]
  have b : (n:ℝ) < 1 := by
    apply (mul_lt_mul_iff_right₀ two_pi_pos).mp
    linarith [hx.1,hy.2]
  norm_cast at a b
  rw [show n = 0 by omega] at eq
  simpa using eq.symm

private theorem normalShift (Ψ : Space ≃ₜ Space) (j : CurvedFace)
    (q p : Plane) (e : normalTube Ψ j 1 (0,q) = normalTube Ψ j 1 (0,p)) :
    ∃ d : Plane, q+d=p ∧ ∀ t z, normalTube Ψ j 1 (t,z+d) = normalTube Ψ j 1 (t,z) := by
  rw [normalTube_base,normalTube_base] at e
  obtain ⟨m,n,eq⟩ := j.emb.injective q p (Ψ.injective e)
  let d : Plane := (2*π*m,2*π*n)
  have per (z) : j.toTestFace.map (z+d) = j.toTestFace.map z :=
    periodic_add_int j.emb.periodicTorus.torusMap_add_θ j.emb.periodicTorus.torusMap_add_φ z m n
  refine ⟨d,eq.symm,?_⟩
  intro t z
  simp only [normalTube,movedPoint,outward,per,movedNormal_descends Ψ j _ _ (per z)]

namespace PhysicalFace

variable (a : PhysicalFace Ψ j)
include a

theorem local_tube (q : Plane) :
    ∃ U ∈ 𝓝 ((0:ℝ),q), InjOn (normalTube Ψ j 1) U := by
  let A := fderiv ℝ (normalTube Ψ j 1) (0,q)
  obtain ⟨N,hn,low⟩ := A.toLinearMap.injective_iff_antilipschitz.mp (a.imm_tube q)
  have d : HasStrictFDerivAt (normalTube Ψ j 1) A (0,q) :=
    (a.smooth_tube 1).hasStrictFDerivAt (by norm_num)
  obtain ⟨U,hu,app⟩ := d.approximates_deriv_on_nhds
    (Or.inr (by positivity : 0 < (2*N:ℝ≥0)⁻¹))
  have pn : 0 < (N:ℝ) := by exact_mod_cast hn
  refine ⟨U,hu,?_⟩
  intro x hx y hy e
  have a := app x hx y hy
  simp only [e,sub_self,zero_sub,norm_neg,NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_ofNat] at a
  have b : ‖x-y‖ ≤ N * ‖A (x-y)‖ := by
    rw [map_sub,← dist_eq_norm,← dist_eq_norm]
    exact low.le_mul_dist x y
  have c := b.trans (mul_le_mul_of_nonneg_left a pn.le)
  field_simp at c
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))


theorem tube_separated :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r s : ℝ, |r| < δ → |s| < δ →
      ∀ q ∈ angularCell, ∀ p ∈ angularCell, normalTube Ψ j 1 (r,q) = normalTube Ψ j 1 (s,p) →
      r = s ∧ movedPoint Ψ j q = movedPoint Ψ j p := by
  simpa only [normalTube_base] using uniform_separation (a.smooth_tube 1).continuous
    a.local_tube (normalShift Ψ j)

theorem normal_injective (R : ℝ) :
    ∀ᶠ Λ : ℝ in atTop, InjOn (normalTube Ψ j Λ) (normalBox R) := by
  obtain ⟨δ,hd,sep⟩ := a.tube_separated
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (R/δ)] with Λ pos hl
  have s (r : ℝ) (hr : r ∈ Icc (-R) R) : |r/Λ| < δ := by
    rw [abs_div,abs_of_pos pos,div_lt_iff₀ pos,mul_comm]
    exact (abs_le.mpr hr).trans_lt ((div_lt_iff₀ hd).mp hl)
  rintro ⟨r,q⟩ hr ⟨t,p⟩ ht eq
  rw [normalTube_scale Ψ j pos.ne',normalTube_scale Ψ j pos.ne'] at eq
  obtain ⟨l,h⟩ := sep _ _ (s _ hr.1) (s _ ht.1) q (turnBox_sub hr.2) p (turnBox_sub ht.2)
    (smul_right_injective _ pos.ne' eq)
  obtain ⟨m,n,mn⟩ := j.emb.injective q p (Ψ.injective h)
  exact Prod.ext ((div_left_inj₀ pos.ne').mp l)
    (Prod.ext (angle_eq hr.2.1 ht.2.1 (n := m) (congrArg Prod.fst mn))
      (angle_eq hr.2.2 ht.2.2 (n := n) (congrArg Prod.snd mn)))

end PhysicalFace

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
