/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewResponsePair

/-! # The half-order height space in the equilibrium labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Response

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

def modes (o : CurvedFace) : Surface →ₗ[ℝ] (FaceMode → ℂ) where
  toFun g := WallLinear.coefficients o g
  map_add' f g := by
    funext k
    simp only [Pi.add_apply,weighted_coeff o (Lp.memLp _),bilinear (weight_cont o k),
      inner_add_left,Complex.ofReal_add]
    rw [← smul_add]
    congr 1
    ring
  map_smul' a f := by
    funext k
    simp only [RingHom.id_apply,Pi.smul_apply,weighted_coeff o (Lp.memLp _),
      bilinear (weight_cont o k),real_inner_smul_left,Complex.ofReal_mul,Complex.real_smul]
    ring

theorem modes_mem (o : CurvedFace) (f : Surface) : Half o f ↔ Memℓp (modes o f) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rfl

def heights (o : CurvedFace) : Submodule ℝ Surface where
  carrier := {g | Half o g}
  zero_mem' := by
    change Half o 0
    rw [modes_mem,map_zero]
    rw [memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)]
    simp
  add_mem' {f g} a b := by
    change Half o (f+g)
    rw [modes_mem,map_add]
    exact ((modes_mem o _).mp a).add ((modes_mem o _).mp b)
  smul_mem' a f h := by
    change Half o (a • f)
    rw [modes_mem,map_smul]
    exact ((modes_mem o _).mp h).const_smul a

theorem label_cost (o : CurvedFace) {g : Label} (c : Continuous g) :
    o.loadHalf (surface c) = o.loadHalf g := by
  rw [WallL2.cost,WallL2.cost]
  apply tsum_congr
  intro k
  have a : ∀ f : Label, areaSpeed o f = WallL2.weighted o f := by
    intro f
    funext z
    simp [areaSpeed,WallL2.weighted,WallL2.weight]
    ring
  have e := surface_coeff o c k
  simp only [WallLinear.coefficients,a] at e
  have p : (0:ℝ) < R k 0 := zero_lt_one.trans_le (Frequency.one_le _ _)
  rw [smul_right_injective _ (Real.sqrt_pos.mpr p).ne' e]

def motion (u : WallData v H μ p q b i o U V D W Ψ C) (a : Motion i o Ψ) :
    heights o :=
  ⟨surface (labels a u.reg u.ref.oo).2.2.1.continuous,
    summable_coeff (h₂ u a) o (fun k => (surface_coeff o _ k).symm)⟩

end Response
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
