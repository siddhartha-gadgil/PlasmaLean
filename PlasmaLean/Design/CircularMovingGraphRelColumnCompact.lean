/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCompactField

/-! # Local uniform compactness and convergence at moving times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column
open Planar.Line
open Metric
open Metric

abbrev Screen := C(ℝ × ℝ, FieldsPair)

theorem compact_screens (L : ℝ≥0) :
    IsCompact {u : Screen | (∀ z, u z ∈ closedBall (0:FieldsPair) (L * dist z 0)) ∧
      LipschitzWith L u} := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have eq : ContinuousMap.toFun '' {u : Screen |
        (∀ z, u z ∈ closedBall (0:FieldsPair) (L * dist z 0)) ∧ LipschitzWith L u} =
        (univ.pi (fun z : ℝ × ℝ => closedBall (0:FieldsPair) (L * dist z 0))) ∩
          {f : ℝ × ℝ → FieldsPair | ∀ t s, dist (f t) (f s) ≤ L * dist t s} := by
      ext f
      constructor
      · rintro ⟨u,⟨a,b⟩,rfl⟩
        exact ⟨fun t _ => a t,fun t s => b.dist_le_mul t s⟩
      rintro ⟨a,b⟩
      have l : LipschitzWith L f := LipschitzWith.of_dist_le_mul b
      exact ⟨⟨f,l.continuous⟩,⟨fun t => a t (mem_univ _),l⟩,rfl⟩
    rw [eq]
    apply (isCompact_univ_pi fun _ => isCompact_closedBall _ _).inter_right
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le ((continuous_apply i).dist (continuous_apply j)) continuous_const
  exact (LipschitzWith.uniformEquicontinuous _ L (fun i => i.property.2)).equicontinuous

theorem stop_zero (J : ℝ × ℝ → Space) {t : ℝ} (p : 0 ≤ t) : stopField J t 0 = 0 := by
  have h := Planar.Line.launch (0 : ℝ → Space) J 0
  rw [stopField,stop_eq (z:=0) (show (0 : ℝ × ℝ).1 ∈ Icc 0 t from ⟨le_rfl,p⟩)]
  exact Prod.ext h.1 (h.2.trans (transverse_eq rfl))

variable {J : ℕ → ℝ × ℝ → Space} {t : ℕ → ℝ} {A B : ℝ}

theorem stopped_compact (p : ∀ n, Prefix (J n) (t n) A B) (pt : ∀ n, 0 ≤ t n)
    (pa : 0 ≤ A) (pb : 0 ≤ B) :
    ∃ (F : Screen) (φ : ℕ → ℕ), StrictMono φ ∧ LipschitzWith (fieldLip A B) F ∧
      TendstoLocallyUniformly (fun n => stopField (J (φ n)) (t (φ n))) F atTop := by
  have l (n) := (p n).lip (pt n) pa pb
  let u : ℕ → Screen := fun n => ⟨_,(l n).continuous⟩
  obtain ⟨F,h,φ,s,e⟩ := (compact_screens (fieldLip A B)).tendsto_subseq (x:=u)
    (fun n => ⟨fun z => by
      have b := (l n).dist_le_mul z 0
      rw [stop_zero _ (pt n)] at b
      exact b,l n⟩)
  exact ⟨F,φ,s,h.2,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp e⟩

theorem moving_values {F : Screen} {z : ℕ → ℝ × ℝ} {x : ℝ × ℝ}
    (h : TendstoLocallyUniformly (fun n => stopField (J n) (t n)) F atTop)
    (v : Tendsto z atTop (𝓝 x)) (a : ∀ᶠ n in atTop, (z n).1 ∈ Icc 0 (t n)) :
    Tendsto (fun n => (electric 0 (J n) (z n),magnetic 0 (J n) (z n))) atTop (𝓝 (F x)) := by
  apply (h.tendsto_comp F.continuous.continuousAt v).congr'
  filter_upwards [a] with n hn
  rw [stopField,stop_eq hn]

theorem frozen_limit {F : Screen} {S : ℝ}
    (h : TendstoLocallyUniformly (fun n => stopField (J n) (t n)) F atTop)
    (ht : Tendsto t atTop (𝓝 S)) (pt : ∀ n, 0 ≤ t n) (x : ℝ × ℝ) :
    F x = F (stopPoint S x) := by
  have l : Tendsto (fun n => stopPoint (t n) x) atTop (𝓝 (stopPoint S x)) :=
    (ht.min tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
  apply tendsto_nhds_unique
    (h.tendsto_comp F.continuous.continuousAt (tendsto_const_nhds (x:=x)))
  apply (h.tendsto_comp F.continuous.continuousAt l).congr'
  filter_upwards with n
  have a : (stopPoint (t n) x).1 ∈ Icc 0 (t n) :=
    ⟨le_min (pt n) (le_max_left _ _),min_le_left _ _⟩
  simp only [stopField,stop_eq a]

theorem Prefix.fields {Y : ℝ × ℝ → Space} {s : ℝ} (p : Prefix Y s A B)
    (pa : 0 ≤ A) (pb : 0 ≤ B) :
    LipschitzOnWith (fieldLip A B) (fun z => (electric 0 Y z,magnetic 0 Y z))
      (Icc 0 s ×ˢ (univ : Set ℝ)) := by
  intro x hx y hy
  have e := p.lip (hx.1.1.trans hx.1.2) pa pb x y
  rwa [stopField,stopField,stop_eq hx.1,stop_eq hy.1] at e

theorem compact_driven {S : ℝ} (p : ∀ n, Prefix (J n) (t n) A B)
    (pt : ∀ n, 0 ≤ t n) (pa : 0 ≤ A) (pb : 0 ≤ B) (ht : Tendsto t atTop (𝓝 S)) :
    ∃ (F : Screen) (φ : ℕ → ℕ), StrictMono φ ∧ LipschitzWith (fieldLip A B) F ∧
      TendstoLocallyUniformly (fun n => stopField (J (φ n)) (t (φ n))) F atTop ∧
      (∀ x, F x = F (stopPoint S x)) ∧
      ∀ (y : ℕ → ℝ) (x : ℝ), Tendsto y atTop (𝓝 x) →
        Tendsto (fun n => (electric 0 (J (φ n)) (t (φ n),y n),
          magnetic 0 (J (φ n)) (t (φ n),y n))) atTop (𝓝 (F (S,x))) := by
  obtain ⟨F,φ,a,b,l⟩ := stopped_compact p pt pa pb
  have w := ht.comp a.tendsto_atTop
  exact ⟨F,φ,a,b,l,frozen_limit (J:=J ∘ φ) l w (fun n => pt (φ n)),
    fun y x c => moving_values (J:=J ∘ φ) (t:=t ∘ φ) l (w.prodMk_nhds c)
      (Eventually.of_forall fun n => ⟨pt (φ n),le_rfl⟩)⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
