/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularEntropy

/-! # Pointwise variation of the global entropy of a regularized pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

open Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
    {φ χ : Weight}


theorem entropy_variation (r : Pulse a h m pm κ p D δ R x₀ u₀ u f)
    (b : Entropy) (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E κ p u) (B κ p D u) c s pm).density
    ∃ v : ℝ, HasDerivAt (fun z => massFunctional (b.lift (f z - d z))) v t ∧
      v ≤ massFunctional (b.term (f t-d t) (residual a h δ f d l t)) := by
  intro d l
  have y := (pull_path (Species.streaming m q pm (E κ p u) (B κ p D u))
    (Pulse.gain a h δ) r.evolution.equation ht).sub
    (comparator_path m q pm (E κ p u) (B κ p D u) c s t)
  have eq : a.gain h δ t (f t) - (ρ+δ⁻¹) • f t - l t =
      residual a h δ f d l t + (multi h δ).generator 1 δ (f t - d t) := by
    rw [a.split,Pulse.residual,map_sub]
    abel
  simp only [Pi.sub_def,← map_sub] at y
  rw [eq] at y
  have g := b.pulled m q pm (E κ p u) (B κ p D u) (y:=fun v => f v - d v) y
  exact ⟨_,mass_deriv m q pm (E κ p u) (B κ p D u) g,mass_dissipates b h pd _ _⟩

def discrepancy (f : ℝ → Total) (χ : Weight) (s : ℝ) := ⇑(f s) - eval χ s

def defect (a : Source q T ρ M N P G) (ν₀ : Fin 6 → ℝ → ℝ)
    (m : Fin 6 → ℝ) (D H : Flight.Field) (δ : ℝ)
    (f : ℝ → Total) (χ : Weight) (s : ℝ) :=
  ⇑(Discrepancy.Comparison.reaction a f s) + jump ν₀ δ (eval χ s) -
    eval (stream m q D H χ) s

theorem discrepancy_ae (f : ℝ → Total) (d : Test χ) (t : ℝ) :
    ⇑(f t - d.density t) =ᵐ[ν] discrepancy f χ t :=
  (Lp.coeFn_sub ..).trans (EventuallyEq.rfl.sub (d.density_ae t))

theorem defect_ae (a : Source q T ρ M N P G) (h : ∀ i, Measurable (ν₀ i))
    (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Flight.Field) (δ : ℝ) (f : ℝ → Total)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i)) (t : ℝ) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q D H c s pm).density
    ⇑(residual a h δ f d l t) =ᵐ[ν] defect a ν₀ m D H δ f χ t := by
  intro d l
  filter_upwards [residual_ae a h m pm D H δ f c s t] with z hz
  exact hz

theorem cap (r : Pulse a h m pm κ p D δ R x₀ u₀ u f) (d : Test χ) :
    ∃ A : ℝ≥0, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, |(f t - d.density t : Total) z| ≤ A := by
  obtain ⟨J,j⟩ := d.bound
  refine ⟨⟨|M|+T*|N|+|J|,by positivity⟩,?_⟩
  intro t ht
  filter_upwards [r.evolution.box t ht,discrepancy_ae f d t] with z h e
  rw [e,discrepancy,Pi.sub_apply]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg h.1]
    exact h.2.trans (add_le_add (le_abs_self _)
      (mul_le_mul ht.2 (le_abs_self _) (by linarith [a.safe.growth]) p))
  · exact (show |eval χ t z| ≤ J by simpa using j t z).trans (le_abs_self _)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
