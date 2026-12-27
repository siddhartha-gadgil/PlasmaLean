/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumTests

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime WeakMoments)
variable {σ : Measure Spacetime} [IsFiniteMeasure σ] {L C : ℝ}

def LimitBox (C : ℝ) (g : Spacetime → Space → ℝ) :=
  Measurable (Function.uncurry g) ∧ ∀ x v, g x v ∈ Icc 0 C

theorem weak_moments {F : ℕ → Spacetime → Space → ℝ}
    (mf : ∀ n, Measurable (Function.uncurry (F n))) (pc : 0 ≤ C)
    (bf : ∀ n, ∀ᵐ z ∂σ.prod (Average.ν L), F n z.1 z.2 ∈ Icc 0 C) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g, LimitBox C g ∧ WeakMoments σ L (F ∘ z) g := by
  let : IsFiniteMeasure (Average.ν L) := ⟨by simp [Average.ν]; finiteness⟩
  obtain ⟨z,hz,h,m,b,w⟩ := weak_density (fun n => Function.uncurry (F n)) mf bf
  let g := fun x v => max 0 (min C (h (x,v)))
  have mg : Measurable (Function.uncurry g) := measurable_const.max (measurable_const.min m)
  have bg (x v) : g x v ∈ Icc 0 C := ⟨le_max_left _ _,max_le pc (min_le_left _ _)⟩
  refine ⟨z,hz,g,⟨mg,bg⟩,?_⟩
  have l (n) : MemLp (Function.uncurry (F n)) 2 (σ.prod (Average.ν L)) :=
    MemLp.of_bound (mf n).aestronglyMeasurable C ((bf n).mono fun _ h => by
      rw [Function.uncurry,Real.norm_of_nonneg h.1]; exact h.2)
  have l' : MemLp (Function.uncurry g) 2 (σ.prod (Average.ν L)) :=
    MemLp.of_bound mg.aestronglyMeasurable C (Eventually.of_forall fun z => by
      rw [Function.uncurry,Real.norm_of_nonneg (bg z.1 z.2).1]; exact (bg z.1 z.2).2)
  intro φ c S ms
  have t := w _ (testWeight_mem ms c.continuous)
  have e : (∫ x, testWeight S φ x * h x ∂σ.prod (Average.ν L)) =
      (∫ x, testWeight S φ x * Function.uncurry g x ∂σ.prod (Average.ν L)) := by
    apply integral_congr_ae
    filter_upwards [b] with x a
    simp [Function.uncurry,g,min_eq_right a.2,max_eq_right a.1]
  rw [e,testWeight_eq ms c.continuous l'] at t
  simp_rw [fun n => testWeight_eq ms c.continuous (l n)] at t
  exact t

theorem weak_six {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    (mf : ∀ i n, Measurable (Function.uncurry (F i n))) (pc : 0 ≤ C)
    (bf : ∀ i n, ∀ᵐ z ∂σ.prod (Average.ν L), F i n z.1 z.2 ∈ Icc 0 C) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : Fin 6 → Spacetime → Space → ℝ, ∀ i,
      LimitBox C (g i) ∧ WeakMoments σ L (F i ∘ z) (g i) := by
  have e (S : Finset (Fin 6)) : ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ i ∈ S, ∃ f,
      LimitBox C f ∧ WeakMoments σ L (F i ∘ z) f := by
    induction S using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨z,hz,w⟩ := ih
      obtain ⟨a,ha,g,mg,t⟩ := weak_moments (F:=F i ∘ z) (fun n => mf i (z n))
        pc (fun n => bf i (z n))
      refine ⟨z ∘ a,hz.comp ha,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|u
      · exact ⟨g,mg,t⟩
      obtain ⟨f,m,l⟩ := w j u
      exact ⟨f,m,fun φ c S ms => (l φ c S ms).comp ha.tendsto_atTop⟩
  obtain ⟨z,hz,w⟩ := e Finset.univ
  choose g mg using fun i => w i (Finset.mem_univ _)
  exact ⟨z,hz,g,mg⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
