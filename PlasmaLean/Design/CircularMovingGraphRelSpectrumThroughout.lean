/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumDiagonal

/-! # Velocity moments on translated patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)

def TestsAt (L : ℝ) (F : Fin 6 → ℕ → Spacetime → Space → ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (x : Spacetime) : Prop :=
  ∀ i, ∀ φ : Space → ℝ, Continuous φ →
    Tendsto (fun n => Kernel.Local.average (Average.ν L) φ (F i n) x) atTop
      (𝓝 (Kernel.Local.average (Average.ν L) φ (g i) x))

def Throughout (S L : ℝ) (F : Fin 6 → ℕ → Spacetime → Space → ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ y ∂volume, TestsAt L F g (WithLp.toLp 2 (t,y))

theorem throughout_of_slab {S L : ℝ} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ}
    (e : ∀ᵐ x ∂volume.restrict (slab S), TestsAt L F g x) : Throughout S L F g := by
  have ms : MeasurableSet (slab S) := measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  rw [ae_restrict_iff' ms] at e
  have h := (WithLp.volume_preserving_toLp ℝ Space).quasiMeasurePreserving.ae e
  rw [Measure.volume_eq_prod] at h
  unfold Throughout
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [Measure.ae_ae_of_ae_prod h,show ∀ᵐ t : ℝ, t ≠ S by simp [ae_iff]] with t ht nt
  intro st
  exact ht.mono fun _ hy => hy ⟨st.1,lt_of_le_of_ne st.2 nt⟩

theorem exhaust {S L C : ℝ} (ps : 0 < S)
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    (sub : ∀ d ∈ Ico 0 S, ∀ K : Set Spacetime, IsCompact K → K ⊆ slab d →
      ∀ z : ℕ → ℕ, StrictMono z → ∃ r : ℕ → ℕ, StrictMono r ∧
        ∃ g : Fin 6 → Spacetime → Space → ℝ, ∀ i, LimitBox C (g i) ∧
          Convergent K L (F i ∘ (z ∘ r)) (g i)) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : Fin 6 → Spacetime → Space → ℝ,
      (∀ i, LimitBox C (g i)) ∧
      (∀ᵐ x ∂volume.restrict (slab S), TestsAt L (fun i => F i ∘ z) g x) ∧
      Throughout S L (fun i => F i ∘ z) g := by
  classical
  obtain ⟨K,d,ck,kd,pd,cov⟩ := windows ps
  obtain ⟨z,hz,h⟩ := nested_diagonal (P:=fun n a => ∃ g : Fin 6 → Spacetime → Space → ℝ,
      ∀ i, LimitBox C (g i) ∧ Convergent (K n) L (F i ∘ a) (g i))
    (fun i => sub _ (pd i) _ (ck i) (kd i))
  choose a le g good using h
  have ms : MeasurableSet (slab S) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  let p : ℕ → Spacetime → Prop := fun n x => x ∉ slab S ∨ x ∈ K n
  have hp (x : Spacetime) : ∃ n, p n x := by
    by_cases h : x ∈ slab S
    · exact (cov x h).imp fun _ hn => Or.inr hn
    exact ⟨0,Or.inl h⟩
  let G := fun i x => g (Nat.find (hp x)) i x
  refine ⟨z,hz,G,fun i => ⟨?_,fun x => (good (Nat.find (hp x)) i).1.2 x⟩,?_⟩
  · exact Measurable.find (f:=fun n => Function.uncurry (g n i))
      (p:=fun n x => p n x.1) (fun n => (good n i).1.1)
      (fun n => (ms.compl.union (ck n).measurableSet).preimage measurable_fst) (fun x => hp x.1)
  suffices e : ∀ᵐ x ∂volume.restrict (slab S), TestsAt L (fun i => F i ∘ z) G x from
    ⟨e,throughout_of_slab e⟩
  rw [ae_restrict_iff' ms]
  have all : ∀ᵐ x ∂volume, ∀ n, x ∈ K n → TestsAt L (fun i => F i ∘ a n) (g n) x :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' (ck n).measurableSet).mp
      (ae_all_iff.mpr fun i => (good n i).2.1)
  filter_upwards [all] with x hx
  intro sx i φ c
  let n := Nat.find (hp x)
  have q := hx n ((Nat.find_spec (hp x)).resolve_left (not_not.mpr sx)) i φ c
  let u := fun j => Kernel.Local.average (Average.ν L) φ (F i j) x
  exact (tendsto_map' (f:=u) (g:=a n) q).mono_left (le n) |>.comp
    (show Tendsto z atTop (map z atTop) from le_rfl)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
