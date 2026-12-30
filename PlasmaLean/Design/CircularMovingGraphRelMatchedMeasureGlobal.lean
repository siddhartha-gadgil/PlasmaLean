/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasurePartition

/-! # A single area-order estimate on all space, six species and every time slice -/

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


namespace Radials
variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)

def coefficient (g : Radials b₀ y L hi) (B : ℝ) :=
  let unit := fun f => unitCost x b₀.Rₘ b₀.D L f
  let sum := fun f => fullCost (unit f) B (b₀.R+10) (layerCap b₀.P b₀.N L)
  sum g.core.factor + sum g.shell.factor + sum g.vacuum.factor

theorem coefficient_nonneg (p : 0 ≤ B) : 0 ≤ g.coefficient B := by
  have h (f : ℝ) :=
    full_nonneg (unit_nonneg x b₀.Rₘ b₀.D L f) p (layer_nonneg b₀.box L) (b₀.R+10)
  exact add_nonneg (add_nonneg (h _) (h _)) (h _)

theorem compared (sg : Sample.Singular L rate) (tr : Trace d.profile d.evolution U)
    (l : 1 ≤ Λ) (band : volume.real (transitionZone v w Λ) ≤ B*(w+13)*Λ^2) :
    Compared U x y Λ (g.coefficient B * (w+13) * Λ^2) := by
  intro t ht
  let I := expand Λ (Mollifier.inside v)
  let O := expand Λ (outsideRegion v)
  let A := closedBall (0:Space) (Λ*(b₀.R+10))
  have i : MeasurableSet I := v.v.dom.oi.measurableSet.preimage (by fun_prop)
  have o : MeasurableSet O := v.v.dom.oo.measurableSet.preimage (by fun_prop)
  have j : I ⊆ O := preimage_mono v.v.dom.nested
  have k : O ⊆ A := (self_subset_thickening d.width O).trans
    ((b₀.volume d.length d.thin).trans (closedBall_subset_closedBall (by
      nlinarith [d.length])))

  have pos := b₀.positive.2.2.2.2.2
  have n : 0 ≤ b₀.R+10 := by positivity
  have y₀ := b₀.positive.2.2.2.1
  have c := g.core.region_mass d.profile d.evolution y₀ l b₀.box sg tr band t ht
    (radial_box g.cfg g.shared.inner t ht) i n (j.trans k)
    (fun b hb => by
      rw [radial_origin]
      simp [LaunchStress.step,show Λ⁻¹ • b ∈ Mollifier.inside v from hb])
  have s := g.shell.region_mass d.profile d.evolution y₀ l b₀.box sg tr band t ht
    (radial_box g.cfg g.shared.outer t ht) (o.diff i) n (sdiff_subset.trans k)
    (fun b hb => by
      rw [radial_origin,Stability.Peak.distribution_fixed x y]
      simp [LaunchStress.step,show Λ⁻¹ • b ∉ Mollifier.inside v from hb.2,
        show Λ⁻¹ • b ∈ outsideRegion v from hb.1])
  have q : Box (b₀.P.A + 10*b₀.N) (0:Cell) := by
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y j
    rw [j]; exact ⟨le_rfl,b₀.box⟩
  have z := g.vacuum.region_mass d.profile d.evolution y₀ l b₀.box sg tr band t ht
    q ((show MeasurableSet A from measurableSet_closedBall).diff o) n sdiff_subset
    (fun b hb => by
      have e : b ∉ O := hb.2
      ext p
      simp [value,distribution,LaunchStress.step,show Λ⁻¹ • b ∉ Mollifier.inside v from
        mt (@j b) e,show Λ⁻¹ • b ∉ outsideRegion v from e])
  have off (b : Space) (e : b ∉ A) : ‖U t b - (0:ℝ → Cell) t‖ = 0 := by
    have f : b ∉ closedBall (0:Space) (Λ*b₀.R + 10) :=
      fun g => e (closedBall_subset_closedBall (by nlinarith) g)
    rw [tr.spatial t b f]
    simp
  have h := integrate_three i o measurableSet_closedBall j k c s z off
  simp only [coefficient,add_mul]
  have eq : (fun z => ‖U t z - sharpCells x y Λ t z‖) =
      fun z => if z ∈ I then ‖U t z - (inventory x).cell t‖ else
        if z ∈ O then ‖U t z - (inventory y).cell t‖ else ‖U t z - (0:ℝ → Cell) t‖ := by
    funext z
    by_cases m : z ∈ I
    · simp only [sharpCells,show z ∈ expand Λ (Mollifier.inside v) from m,ite_true,m]
    by_cases n : z ∈ O <;> simp [sharpCells,← show I = expand Λ (Mollifier.inside v) by rfl,
      ← show O = expand Λ (outsideRegion v) by rfl,m,n]
  rw [eq]
  exact h

end Radials

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
