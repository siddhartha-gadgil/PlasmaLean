/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnIdentifyScalar

/-! # Identification of the electric and magnetic pair on every open pulse slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column
open Planar.Line
open Metric

variable {J : ℕ → ℝ × ℝ → Space} {Y : ℝ × ℝ → Space} {S A B t : ℝ}
    {u : ℕ → ℝ} {F : Screen}
    (p : ∀ n, Prefix (J n) (u n) A B) (hu : Tendsto u atTop (𝓝 S))
    (l : TendstoLocallyUniformly (fun n => stopField (J n) (u n)) F atTop)
    (weak : WeakCurrent J Y S) (m : ∀ j : Fin 3, Bounded (fun z => Y z j))

include p hu l weak m in
theorem identify_slice (ht : t ∈ Ico 0 S) :
    ∀ᵐ x : ℝ, F (t,x) = (electric 0 Y (t,x), magnetic 0 Y (t,x)) := by
  have a := hu.eventually (lt_mem_nhds ht.2)
  have e (x : ℝ) := moving_values l (tendsto_const_nhds (x:=(t,x)))
    (a.mono fun n hn => ⟨ht.1,hn.le⟩)
  have b : ∀ᶠ n in atTop, ∀ s ∈ Icc 0 t, ∀ x, ‖J n (s,x)‖ ≤ A :=
    a.mono fun n hn s hs => (p n).size s ⟨hs.1,hs.2.trans hn.le⟩
  have h (σ : ℝ) (j : Fin 3) (f : FieldsPair → ℝ) (cf : Continuous f)
      (r : ∀ n x, f (electric 0 (J n) (t,x),magnetic 0 (J n) (t,x)) =
        driven σ (fun z => J n z j) (t,x)) :
      ∀ᵐ x : ℝ, f (F (t,x)) = driven σ (fun z => Y z j) (t,x) := by
    refine identify_scalar (fun n => (p n).continuous) b weak ht σ j (m j)
      (cf.comp (F.continuous.comp (continuous_const.prodMk continuous_id))) ?_
    intro x
    exact (cf.continuousAt.tendsto.comp (e x)).congr' (Eventually.of_forall fun n => r n x)
  have h₀ := h 1 0 (fun z => z.1 0 + z.2 1) (by fun_prop)
    (fun n x => (driven_modes (J n) (t,x)).1)
  have h₁ := h (-1) 0 (fun z => z.1 0 - z.2 1) (by fun_prop)
    (fun n x => (driven_modes (J n) (t,x)).2.1)
  have h₂ := h 1 1 (fun z => z.1 1 - z.2 0) (by fun_prop)
    (fun n x => (driven_modes (J n) (t,x)).2.2.1)
  have h₃ := h (-1) 1 (fun z => z.1 1 + z.2 0) (by fun_prop)
    (fun n x => (driven_modes (J n) (t,x)).2.2.2.1)
  have h₄ := h 0 2 (fun z => z.1 2) (by fun_prop)
    (fun n x => (driven_modes (J n) (t,x)).2.2.2.2.1)
  filter_upwards [h₀,h₁,h₂,h₃,h₄] with x a₀ a₁ a₂ a₃ a₄
  have b₂ : (F (t,x)).2 2 = 0 := by
    have d := (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp (e x))
    exact tendsto_nhds_unique d (tendsto_const_nhds.congr' (Eventually.of_forall
      fun n => (driven_modes (J n) (t,x)).2.2.2.2.2.symm))
  obtain ⟨w₀,w₁,w₂,w₃,w₄,w₅⟩ := driven_modes Y (t,x)
  apply Prod.ext
  · ext i
    fin_cases i
    · linarith! only [a₀,a₁,w₀,w₁]
    · linarith! only [a₂,a₃,w₂,w₃]
    · exact a₄.trans w₄.symm
  · ext i
    fin_cases i
    · linarith! only [a₂,a₃,w₂,w₃]
    · linarith! only [a₀,a₁,w₀,w₁]
    · exact b₂.trans w₅.symm


include m in
theorem pair_meas :
    Measurable (fun z => (electric 0 Y z,magnetic 0 Y z)) := by
  have d (σ : ℝ) (j : Fin 3) := driven_meas σ (m j).1
  have h := recover.continuous.measurable.comp ((d 1 0).prodMk
    ((d (-1) 0).prodMk ((d 1 1).prodMk ((d (-1) 1).prodMk (d 0 2)))))
  simpa [electric,magnetic,p₀,p₁,m₀,m₁,Planar.Line.normal,mode,recover,Function.comp_def] using h

include p hu l weak m in
theorem identify_driven :
    ∀ᵐ z ∂Planar.slab S, F z = (electric 0 Y z,magnetic 0 Y z) := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun F.continuous.measurable (pair_meas m))).mpr
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  have e : ∀ᵐ s : ℝ, s ≠ S := by simp [ae_iff]
  filter_upwards [e] with s n hs
  exact identify_slice p hu l weak m ⟨hs.1.le,lt_of_le_of_ne hs.2 n⟩


include weak in
theorem WeakCurrent.subseq {φ : ℕ → ℕ} (a : StrictMono φ) :
    WeakCurrent (J ∘ φ) Y S :=
  fun t ht j ψ c k => (weak t ht j ψ c k).comp a.tendsto_atTop

include p hu weak m in
theorem identified_compact (pt : ∀ n, 0 ≤ u n) (pa : 0 ≤ A) (pb : 0 ≤ B) :
    ∃ (G : Screen) (φ : ℕ → ℕ), StrictMono φ ∧ LipschitzWith (fieldLip A B) G ∧
      TendstoLocallyUniformly (fun n => stopField (J (φ n)) (u (φ n))) G atTop ∧
      (∀ x, G x = G (stopPoint S x)) ∧
      (∀ t ∈ Ico 0 S, ∀ᵐ x : ℝ, G (t,x) = (electric 0 Y (t,x),magnetic 0 Y (t,x))) ∧
      (∀ᵐ z ∂Planar.slab S, G z = (electric 0 Y z,magnetic 0 Y z)) ∧
      ∀ (y : ℕ → ℝ) (x : ℝ), Tendsto y atTop (𝓝 x) →
        Tendsto (fun n => (electric 0 (J (φ n)) (u (φ n),y n),
          magnetic 0 (J (φ n)) (u (φ n),y n))) atTop (𝓝 (G (S,x))) := by
  obtain ⟨G,φ,a,b,c,d,e⟩ := compact_driven p pt pa pb hu
  have q (n) : Prefix ((J ∘ φ) n) ((u ∘ φ) n) A B := p (φ n)
  exact ⟨G,φ,a,b,c,d,
    fun _ ht => identify_slice q (hu.comp a.tendsto_atTop) c (weak.subseq a) m ht,
    identify_driven q (hu.comp a.tendsto_atTop) c (weak.subseq a) m,e⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
