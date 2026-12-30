/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureFieldTotal

/-! # One constant for every field time and all angular rates -/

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


def FieldsCompared (d : BalancedPulse b₀ W S₀ w Λ L F hi rate) (B : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 10, FieldTotal
    (forced (field v d.width d.length) (fun s => -d.evolution.J s) t)
    (field v d.width d.length) B

theorem FieldsCompared.mono {d : BalancedPulse b₀ W S₀ w Λ L F hi rate}
    (h : FieldsCompared d B) (l : B ≤ C) : FieldsCompared d C :=
  fun t ht => ⟨(h t ht).first,(h t ht).second,(h t ht).sum.trans l⟩

open FieldCost in
theorem Radials.field_uniform (g : Radials b₀ y L hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → ∀ᶠ Λ : ℝ in atTop,
      ∀ {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {rate : Fin 6 → ℝ → ℝ}
        (d : BalancedPulse b₀ W S₀ w Λ L F hi rate), Sample.Singular L rate →
        ∀ U, Trace d.profile d.evolution U → FieldsCompared d (C*(w+14)*Λ^2) := by
  obtain ⟨B,p,h⟩ := propagated_volume v
  obtain ⟨H,cap⟩ := v.cap
  let G := FieldCost.shell H e (b₀.P.A+10*b₀.N) L
  let C := fullCost (price (power g)) (densityCost B) (b₀.R+20) (price (G^2))
  have n : 0 ≤ C := full_nonneg (price_nonneg (power_nonneg g)) (density_nonneg p.le)
    (price_nonneg (sq_nonneg _)) _
  refine ⟨C+1,add_pos_of_nonneg_of_pos n zero_lt_one,?_⟩
  intro w pw
  filter_upwards [h (w+1) (by positivity),eventually_ge_atTop (1:ℝ)] with Λ band l
  rw [show w+1+13 = w+14 by ring] at band
  intro W S₀ rate d sg U tr
  refine FieldsCompared.mono (B:=C*(w+14)*Λ^2) ?_ (by
    gcongr
    exact le_add_of_nonneg_right zero_le_one)
  intro t ht
  have z := outside d tr l ht
  have j := b₀.positive.2.2.2.2.2
  apply total z
  refine packed l pw (by positivity) (price_nonneg (power_nonneg g))
    (price_nonneg (sq_nonneg G)) _ (mix_nonneg (residual d t)) band
    (integrable_mix _ measure_closedBall_lt_top.ne) ?_ ?_ ?_
  · filter_upwards [z] with x hx h
    change FieldCost.mix (residual d t) x = 0
    simp [FieldCost.mix,hx h]
  · intro b hb
    exact local_mix (power_nonneg g) ⟨(div_pos d.width d.length).le,
      (div_le_one d.length).mpr d.thin⟩ (far g d sg tr hb ht)
  intro b
  have c : ‖localization b 1 (residual d t)‖^2 ≤ G^2*1^2 := by
    rw [one_pow,mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (FieldCost.bound d.profile d.evolution cap tr b₀.box b ht) _
  simpa only [mul_one,FieldCost.residual] using local_mix (sq_nonneg G) ⟨zero_le_one,le_rfl⟩ c

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
