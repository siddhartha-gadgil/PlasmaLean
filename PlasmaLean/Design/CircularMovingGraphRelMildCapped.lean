/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildSlot

/-! # Propagation of separate bounds on fuel amplitudes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (k : MaxwellGroup.Kernel)
  {T : ℝ} (p : 0 ≤ T) (D : Field)

variable {T₀ ρ M N : ℝ} {S : Set (Fin 6)} {F : ℝ → Total → Total}
  {K : ℝ≥0} {f : ℝ → Total} {x₀ : Total} {u : History T}

theorem mask_flight (ρ s t : ℝ) (u : History T) (S : Set (Fin 6)) (x : Total) :
    mask S (carry (flights m q pm k p D 1 u) ρ s t x) =
      carry (flights m q pm k p D 1 u) ρ s t (mask S x) := by
  rw [carried,carried,map_smul,flights,mask_transport]

variable {m q pm k p D}
theorem Solves.project {U : ℝ → ℝ → Total →ₗᵢ[ℝ] Total}
    (e : Solves U ρ F x₀ T f) (b : Gain F K T) (g : Streaming U) (L : Total →L[ℝ] Total)
    (c : ∀ s t x, L (carry U ρ s t x) = carry U ρ s t (L x)) :
    Solves U ρ (fun t _ => L (F t (f t))) (L x₀) T (fun t => L (f t)) := by
  refine ⟨L.continuous.comp e.cont,?_⟩
  intro t ht
  have i : Continuous (fun s => carry U ρ s t (F s (f s))) :=
    (g.carry_cont ρ).comp (continuous_id.prodMk (continuous_const.prodMk (b.along e.cont)))
  rw [e.equation t ht,map_add,c,← L.intervalIntegral_comp_comm (i.intervalIntegrable ..)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact c s t _

theorem Solves.capped (e : Solves (flights m q pm k p D 1 u) ρ F x₀ T f)
    (b : Gain F K T) (j : 0 ≤ ρ) (l : 0 ≤ M) (a : Capped S M x₀)
    (v : ∀ s ∈ Icc 0 T, Capped S (ρ*M) (F s (f s))) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Capped S M (f t) := by
  have g : Gain (fun t (_ : Total) => mask S (F t (f t))) 0 T :=
    ⟨(mask S).continuous.comp ((b.along e.cont).comp continuous_fst),
      fun _ _ => LipschitzWith.const _⟩
  have w := e.project b (streams m q pm k p D 1 ENNReal.one_ne_top u) (mask S)
    (fun s t x => mask_flight m q pm k p D ρ s t u S x)
  have y := w.box (streams m q pm k p D 1 ENNReal.one_ne_top u)
    (preserves_box m q pm k p D 1 u) g (a.mask_box l) (N := 0)
    (fun s hs => by simpa only [mul_zero,add_zero] using
      (v s hs).mask_box (mul_nonneg j l)) ht
  simp only [mul_zero,add_zero] at y
  exact y.masked

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
