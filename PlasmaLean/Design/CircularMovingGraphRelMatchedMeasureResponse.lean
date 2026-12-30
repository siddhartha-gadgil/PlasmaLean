/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureSlice

/-! # The unfiltered resolved field as the limit of observed local histories -/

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
  {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


variable (g : Benchmark v s P T L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e T p P P₀ R N Q L s rate a.data.total T)
open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Discrepancy.Rays
open PlanarCap Pulse.Discrepancy.Comparison
open Column.Sheet


def history (m : Solution v pw pl e T p P P₀ R N Q L s rate a.data.total T) :=
  forced (field v pw pl) (fun t => -m.J t)

theorem response (m : Solution v pw pl e T p P P₀ R N Q L s rate a.data.total T)
    (b : Space) (d : ℝ) {A : ℝ} (i : A ∈ Ico (0:ℝ) T) :
    Response (fun n => (m.run n).pos.le) m.k (fun n => prefixHistory (m.run n).le (m.run n).u)
      (fun _ => 0) m.z b d A (field v pw pl) (Pulse.sourceMoment masses (charges e) L m.g) := by
  have box (n) : P.A+(m.run n).time*N ≤ P.A+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (m.run n).le (m.run n).source.safe.growth) _
  have cf n : P.A+(m.run n).time*N ≤ stopBudget P T N := (box n).trans (le_max_left _ _)
  apply m.sample.response (src:=fun n => (m.run n).source.prefix (m.run n).le)
    (M:=fun _ => P.A) (N:=fun _ => N) (P:=fun _ => Q) (R:=fun _ => Λ * R)
    (δ:=m.ε) (p:=fun n => (m.run n).pos.le) (D:=fun n => (m.run n).D)
    (x:=fun _ => a.data.total) (Y:=fun _ => field v pw pl)
    (u:=fun n => prefixHistory (m.run n).le (m.run n).u)
    (fun n => (m.run n).pulse) i m.unit m.thin cf
  simp only [neg_zero,MaxwellGroup.Kernel.moved_zero]
  exact tendsto_const_nhds

/-- The localization of the forced limit on the full space agrees with
the limit of the observed histories on the same ball. -/
theorem observed (m : Solution v pw pl e T p P P₀ R N Q L s rate a.data.total T)
    (b : Space) (d : ℝ) {A : ℝ} (i : A ∈ Ico (0:ℝ) T) :
    ∃ W : ℕ → ℝ → MaxwellGroup.State,
      (∀ n t, ∀ᵐ y, W n t y = (m.k (m.z n)).observe
        (MaxwellGroup.extend (m.run (m.z n)).pos.le
          (prefixHistory (m.run (m.z n)).le (m.run (m.z n)).u) t) y) ∧
      ∀ t ∈ Icc (0:ℝ) A, Tendsto (fun n => localization b d (W n t))
        atTop (𝓝 (localization b d (history a m t))) := by
  obtain ⟨G,j,gj,W,e,l⟩ := response a m b d i
  refine ⟨W,by simpa only [zero_add] using e,?_⟩
  intro t ht
  have h : ∀ᵐ s ∂volume.restrict (Ioc 0 A), ∀ᵐ x, x ∈ ball b (d+A) →
      G s x = m.J s x := by
    filter_upwards [gj,ae_mono (Measure.restrict_mono
      (Ioc_subset_Ioc_right i.2.le) le_rfl) m.law.current] with s h k
    filter_upwards [h,k] with x a b l
    rw [a,b,indicator_of_mem (ball_subset_ball (by linarith) l)]
  have a := local_eq (FieldData.cone_agree ht j m.law.timeInt.integrableOn
    (V:=(field v pw pl)) (V':=(field v pw pl)) (ae_of_all _ fun _ _ => rfl) h)
  rw [map_sub,sub_eq_zero] at a
  unfold history
  rw [← a]
  exact l.tendsto_at ht

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
