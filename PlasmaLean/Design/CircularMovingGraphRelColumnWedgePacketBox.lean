/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketMoment

/-! # Planar packet boxes for the spherical comparison theorem -/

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

/-- A single choice of the pointwise bound works for all the boxes,
including every dyadic cutoff and the singular density. -/
def boxOf (d : Discrepancy T L C m) (h : Weight ν) : Cone.Box where
  val t z x := density T m ν (t,stack x z)
  bound := budget L C
  nonneg _ _ _ := d.density_nonneg h _
  le _ _ _ := d.density_bound h _
  meas := (d.measure_density h).comp (measurable_fst.prodMk
    (stack_meas.comp (measurable_snd.snd.prodMk measurable_snd.fst)))

theorem val_eq (d : Discrepancy T L C m) (h : Weight ν) (t : ℝ) (x : Space) :
    (boxOf d h).val t (x 2) (lateral x) = density T m ν (t,x) := by
  simp only [boxOf,stack_lateral]

theorem wedge (d : Discrepancy T L C m) (h : Weight ν) :
    (boxOf d h).Wedge T :=
  ae_of_all _ fun t => ae_of_all _ fun z u => ae_of_all _ fun x =>
    d.density_zero ν (y := (t,stack x z)) u.le

def ordinary (d : Discrepancy T L C m) := boxOf d one_weight

def activeSingular (d : Discrepancy T L C m) (α : Fin 6 → ℝ) :=
  boxOf d (singular_weight α)

theorem ordinary_eq (d : Discrepancy T L C m) {t : ℝ} (j : t ∈ Ioc 0 T)
    (z : ℝ) (x : Cone.Tangent) :
    (ordinary d).val t z x = ∑ i, ∫ p, m i (t,stack x z,p) := by
  simp [ordinary,boxOf,density,weighted,phase,one,j.1,j.2]

theorem singular_eq (d : Discrepancy T L C m) (α : Fin 6 → ℝ)
    {t : ℝ} (j : t ∈ Ioc 0 T) (z : ℝ) (x : Cone.Tangent) :
    (activeSingular d α).val t z x =
      ∑ i, if 0 < α i then ∫ p, m i (t,stack x z,p) / ‖p‖^2 else 0 := by
  simp only [activeSingular,boxOf,density]
  apply Finset.sum_congr rfl
  intro i _
  by_cases a : 0 < α i
  · simp [weighted,singular,a,phase,j.1,j.2,invSquare,div_eq_mul_inv,mul_comm]
  · simp [weighted,singular,a]

theorem density_eq (d : Discrepancy T L C m) (h : Weight ν) {t : ℝ} (j : t ∈ Ioc 0 T)
    (z : ℝ) (x : Cone.Tangent) :
    (boxOf d h).val t z x =
      ∑ i, ∫ p, ν i (t,stack x z,p)*m i (t,stack x z,p) := by
  simp [boxOf,density,weighted,phase,j.1,j.2]

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
