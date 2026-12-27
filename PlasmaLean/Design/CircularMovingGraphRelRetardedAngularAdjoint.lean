/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedLight

/-! # Angular collisions on retarded rays -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup MaxwellGroup.Kirchhoff Metric RelJump
open Average (Spacetime)
open scoped RealInnerProductSpace ContDiff

variable {m : Fin 6 → ℝ} {b : Symbol} {k : Space → ℝ} {L C : ℝ} {f : Total}
    {rate : Fin 6 → ℝ → ℝ}

theorem generator_off (h : ∀ i, Measurable (rate i)) (δ : ℝ)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f z = 0) :
    ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → (multi h δ).generator 1 δ f z = 0 := by
  filter_upwards [(multi h δ).generator_ae 1 δ f,off,
    ae_all_iff.mpr fun j => ((multi h δ).mp j).quasiMeasurePreserving.ae off] with z a g u l
  rw [a,Finset.sum_eq_zero (fun j _ => u j (by
    simpa only [mem_closedBall_zero_iff,multi_norm] using l)),g l]
  simp

theorem adjoint_closed (h : ∀ i, Measurable (rate i)) (δ : ℝ)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f z = 0)
    {g : Phase → ℝ} (c : Continuous g) {B : ℝ}
    (bd : ∀ z, z.2.2 ∈ closedBall 0 L → ‖g z‖ ≤ B) :
    Integrable (fun z => (multi h δ).generator 1 δ f z * g z) ν ∧
    (∫ z, (multi h δ).generator 1 δ f z * g z ∂ν) =
      ∫ z, f z * AngleTest.operator (fun p => g (z.1,z.2.1,p)) z.2.2 (rate z.2.1 ‖z.2.2‖) δ ∂ν := by
  let G := fun z => max (-|B|) (min |B| (g z))
  have a (z) : ‖G z‖ ≤ |B| := abs_le.mpr ⟨le_max_left _ _,
    max_le (neg_le_self (abs_nonneg _)) (min_le_left _ _)⟩
  have d (z) (u : z.2.2 ∈ closedBall 0 L) : G z = g z := by
    have b := abs_le.mp ((bd z u).trans (le_abs_self B))
    exact (congrArg (max (-|B|)) (min_eq_right b.2)).trans (max_eq_right b.1)
  have cg : Continuous G := continuous_const.max (continuous_const.min c)
  have j : (fun z => (multi h δ).generator 1 δ f z * g z) =ᵐ[ν]
      (fun z => (multi h δ).generator 1 δ f z * G z) := by
    filter_upwards [generator_off h δ off] with z hz
    by_cases u : z.2.2 ∈ closedBall 0 L
    · rw [d z u]
    simp [hz u]
  refine ⟨((L1.integrable_coeFn _).mul_bdd cg.aestronglyMeasurable
    (ae_of_all _ a)).congr j.symm,?_⟩
  rw [integral_congr_ae j,adjoint _ (multi_paired h δ) δ cg a f]
  apply integral_congr_ae
  filter_upwards [off] with z hz
  by_cases u : z.2.2 ∈ closedBall 0 L
  · rw [d z u,Finset.sum_congr (s₂:=Finset.univ) rfl (fun j _ =>
      d ((multi h δ).phase j z) (by simpa only [mem_closedBall_zero_iff,multi_norm] using u))]
    rfl
  simp [hz u]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
