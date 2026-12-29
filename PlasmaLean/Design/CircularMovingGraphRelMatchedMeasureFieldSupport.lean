/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureFieldCone

/-! # Compact propagation of the Maxwell increment despite the long-range initial field -/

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

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}


namespace FieldCost

theorem layer_gas (pl : 0 < Λ) (v : Device τ β) :
    thickening w (expand Λ (faces v)) ⊆ gas v w Λ := by
  have sub : expand Λ (faces v) ⊆ closure (expand Λ (outsideRegion v)) := by
    rw [expand_closure pl]
    exact preimage_mono (union_subset
      (frontier_subset_closure.trans (closure_mono v.v.dom.nested)) frontier_subset_closure)
  intro x hx
  obtain ⟨z,h,i⟩ := mem_thickening_iff.mp hx
  change x ∈ thickening w (expand Λ (outsideRegion v))
  rw [← thickening_closure]
  exact mem_thickening_iff.mpr ⟨z,sub h,i⟩

variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)

def residual (d : BalancedPulse b₀ W S₀ w Λ L F hi rate) (t : ℝ) :=
  history d.profile d.evolution t - field v d.width d.length

theorem outside (tr : Trace d.profile d.evolution U) (l : 1 ≤ Λ)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume, z ∉ closedBall 0 (Λ*(b₀.R+20)) → residual d t z = 0 := by
  let A := closedBall (0:Space) (Λ*b₀.R+10)
  have i : thickening w (expand Λ (faces v)) ⊆ A :=
    (layer_gas d.length v).trans ((b₀.volume d.length d.thin).trans
      (closedBall_subset_closedBall (le_add_of_nonneg_right (by norm_num))))
  have st (b : Space) (r : ℝ) (j : Disjoint (closedBall b r) A) :
      WaveZone.Stationary (field v d.width d.length) b r := by
    apply field_quiet u d.width d.length
    exact fun _ h z => disjoint_left.mp j (ball_subset_closedBall h) (i z)
  have g := WaveZone.static_support st
    ((source_cap d.profile d.evolution tr).mono fun _ h => h.mono fun _ k => k.2)
    d.evolution.whole.timeInt.neg ht
  have s : cthickening t A ⊆ closedBall (0:Space) (Λ*(b₀.R+20)) := by
    have pr := b₀.positive.2.2.2.2.2
    have pl := d.length
    rw [cthickening_closedBall ht.1 (by positivity)]
    exact closedBall_subset_closedBall (by nlinarith [ht.2])
  filter_upwards [g,Lp.coeFn_sub (history d.profile d.evolution t)
    (field v d.width d.length)] with z h c n
  rw [residual,c,Pi.sub_apply,sub_eq_zero]
  exact h (mt (@s z) n)

end FieldCost

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
