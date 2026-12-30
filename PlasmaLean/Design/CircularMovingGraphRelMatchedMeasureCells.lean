/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureEvery

/-! # From squared phase error to full momentum-cell discrepancy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


variable (g : Benchmark v s P 10 L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e 10 p P P₀ R N Q L s rate a.data.total 10)
open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}


theorem cells {D : Set Space} {B t : ℝ} (h : AtTime U Y D L B t)
    (ref : ReferenceCell v.a s P 10 L Y V) (fd : volume D ≠ ⊤)
    (tr : Trace a m U) (ht : t ∈ Icc 0 10) :
    CellsClose U V D t (Species.μ.real (allSlots L)*B) := by
  obtain ⟨f,m,e,g⟩ := h
  have j := (m.restrict (D ×ˢ allSlots L)).sub (homogeneous_lp ref fd t)
  have i := (memLp_two_iff_integrable_sq j.aestronglyMeasurable).mp j
  change Integrable (fun z => (f z - homogeneous Y t z)^2) (slabMeasure D L) at i
  have a : slabMeasure D L = (volume.restrict D).prod (Species.μ.restrict (allSlots L)) :=
    (Measure.prod_restrict _ _).symm
  rw [a] at i g
  rw [integral_prod _ i] at g
  let M := Species.μ.real (allSlots L)
  have k : ∀ᵐ x ∂volume.restrict D, ‖U t x - V t‖^2 ≤
      M * (∫ y in allSlots L, (f (x,y) - homogeneous Y t (x,y))^2 ∂Species.μ) := by
    filter_upwards [ae_restrict_of_ae e,i.prod_right_ae] with x hx jx
    apply Stability.cell_norm (f:=fun y => f (x,y) - homogeneous Y t (x,y)) _ _ jx
    · filter_upwards [Lp.coeFn_sub (U t x) (V t),hx,ref.agrees _ ht] with y a b c
      rw [a,Pi.sub_apply,b,c]; rfl
    filter_upwards [Lp.coeFn_sub (U t x) (V t),tr.support t x,ref.cap _ ht] with y a b c l
    have n : y.2 ∉ closedBall (0:Space) L := fun j => l ⟨mem_univ _,j⟩
    rw [a,Pi.sub_apply,b n,c n,sub_self]
  have mg := i.integral_prod_left.const_mul M
  have sm : StronglyMeasurable (U t) :=
    tr.meas.comp_measurable (measurable_const.prodMk measurable_id)
  have ju : IntegrableOn (fun x => ‖U t x - V t‖^2) D := by
    refine mg.mono' ((sm.sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [k] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨ju,(integral_mono_ae ju mg k).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left g ENNReal.toReal_nonneg


/-- The cell norm is L¹ in momentum, summed over the six species. This
controls Lipschitz readouts of every solution trace, including at
the terminal time. -/
structure Error (U : ℝ → Space → Cell) (V : ℝ → Cell) (Y : Pulse.Exterior.Profile)
    (D : Set Space) (L B : ℝ) : Prop where
  phase : ∀ t ∈ Icc (0:ℝ) 10, AtTime U Y D L (6*B) t
  cells : ∀ t ∈ Icc (0:ℝ) 10, CellsClose U V D t (Species.μ.real (allSlots L)*(6*B))

theorem transfer (ref : ReferenceCell v.a s P 10 L Y V)
    {D : Set Space} (md : MeasurableSet D) (fd : volume D ≠ ⊤)
    (h₀ : 0 ≤ P.A+10*N) (sg : Sample.Singular L rate) (tr : Trace a m U)
    (est : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ i : Fin 6,
      IntegrableOn (discrepancy a m Y i t) D ∧ (∫ z in D, discrepancy a m Y i t z) ≤ B) :
    Error U V Y D L B := by
  have s := every a m ref md fd h₀ sg tr est
  exact ⟨s,fun _ t => cells a m (s _ t) ref fd tr t⟩

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
