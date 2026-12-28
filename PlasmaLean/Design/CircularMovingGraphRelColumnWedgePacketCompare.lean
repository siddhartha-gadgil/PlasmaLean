/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketSingular

/-! # Pointwise comparison for each regularized discrepancy packet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T C L R ε : ℝ} {m ν : Fin 6 → Domain → ℝ} {α : Fin 6 → ℝ}

variable (d : Discrepancy T L C m)

include d in
theorem singular_le (e : 0 < ε) (h : Weight ν) (f : Price α ε ν) (y : ℝ × Space) :
    density T m (singular α) y ≤ 3*density T m ν y + (24*π*C)*ε := by
  let r := fun (i : Fin 6) (p : Space) => 3 * weighted T m ν i (y.1,y.2,p) + small C ε p
  have b (i : Fin 6) : Integrable (r i) :=
    ((d.fiber h i _ _).const_mul 3).add (small_integrable _ _)
  have k (i : Fin 6) : (∫ p, r i p) =
      3 * (∫ p, weighted T m ν i (y.1,y.2,p)) + C * (4*π*ε) := by
    rw [show r i = fun p => 3 * weighted T m ν i (y.1,y.2,p) + small C ε p from rfl,
      integral_add ((d.fiber h i _ _).const_mul 3) (small_integrable _ _),
      integral_const_mul,small_mass C e]
  have l : density T m (singular α) y ≤ ∑ i, ∫ p, r i p :=
    Finset.sum_le_sum fun i _ => integral_mono (d.fiber (singular_weight α) i _ _) (b i)
      fun p => d.compare e h f i (y.1,y.2,p)
  refine l.trans_eq ?_
  simp_rw [k]
  rw [density,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const]
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem singular_box {A : ℝ} (a : 3 ≤ A) (c : 24*π*C ≤ A)
    (e : 0 < ε) (h : Weight ν) (f : Price α ε ν) (t z : ℝ) (x : Cone.Tangent) :
    (activeSingular d α).val t z x ≤ A*(boxOf d h).val t z x + A*ε :=
  (singular_le d e h f (t,stack x z)).trans (add_le_add
    (mul_le_mul_of_nonneg_right a (d.density_nonneg h _))
    (mul_le_mul_of_nonneg_right c e.le))

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
