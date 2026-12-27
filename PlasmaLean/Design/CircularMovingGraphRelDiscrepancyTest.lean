/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetCompact
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySample

/-! # Density and residual identities for smooth three-dimensional comparison profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

theorem jump_density (d : Test χ) (h : ∀ i, Measurable (rate i)) (δ t : ℝ) :
    (⇑((multi h δ).generator 1 δ (d.density t))) =ᵐ[ν] eval (jumpWeight rate δ χ) t := by
  filter_upwards [(multi h δ).generator_ae 1 δ (d.density t),d.density_ae t,
    ae_all_iff.mpr fun j => ((multi h δ).mp j).quasiMeasurePreserving.ae
      (d.density_ae t)] with z a b c
  simp only [a,b,c]
  rfl

theorem jump_int (w : Test φ) (h : ∀ i, Measurable (rate i)) (δ t : ℝ) (y : Total) :
    Integrable (fun z => y z * eval (jumpWeight rate δ φ) t z) ν := by
  obtain ⟨C,b⟩ := w.bound
  have g := (Lp.stronglyMeasurable _).aestronglyMeasurable.congr (jump_density w h δ t)
  refine (L1.integrable_coeFn y).mul_bdd g (c:=(6*C/6+C)/‖δ‖) ?_
  have e (z) : ‖eval φ t z‖ ≤ C := by simpa only [Complex.norm_real] using b t z
  filter_upwards with z
  let f := fun j => eval φ t ((multi h δ).phase j z)
  change ‖((∑ j, f j)/6-eval φ t z)/δ‖ ≤ _
  rw [norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ (e z)
  rw [norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (norm_sum_le _ _).trans ?_
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => e ((multi h δ).phase j z))).trans_eq
    (by simp [Turn])

def reaction (a : Source q T ρ M N P G) (f : ℝ → Total) (t : ℝ) : Total :=
  a.spatial t (f t) - ρ • f t

theorem residual_ae (a : Source q T ρ M N P G) (h : ∀ i, Measurable (rate i))
    (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Flight.Field) (δ : ℝ) (f : ℝ → Total)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i)) (t : ℝ) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q D H c s pm).density
    ∀ᵐ z ∂ν, residual a h δ f d l t z =
      reaction a f t z + eval (jumpWeight rate δ χ) t z - eval (stream m q D H χ) t z := by
  intro d l
  let v := (multi h δ).generator 1 δ (d t)
  filter_upwards [Lp.coeFn_sub (reaction a f t+v) (l t),Lp.coeFn_add (reaction a f t) v,
    jump_density (χ:=χ) ⟨fun i => (c i).continuous,s⟩ h δ t,
    (stream_test m q D H c s pm).density_ae t] with z g b j e
  change (reaction a f t+v-l t) z = _
  exact g.trans (congrArg₂ (· - ·) (b.trans (congrArg (_ + ·) j)) e)

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
