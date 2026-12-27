/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphExitTransport

/-! # A phase integral split between survivors and absorbed particles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q T b h : ℝ}
  {K : ℝ × ℝ → Space} {U : Set Space} {A : Set (ℝ × ℝ)}
  {N : ℝ × ℝ → Space} {J : ℝ × ℝ → ℝ} {w : ExitChart U K A}


def launch (U : Set Space) : Set PhasePoint := {x | x.1 ∈ U}

namespace ModalFlow

variable (F : ModalFlow B ψ m q) (z : V)

/-- The set of initial points surviving a closed time interval. -/
def stays (U : Set Space) (h : ℝ) :=
  {x : PhasePoint | ∀ t ∈ Icc 0 h, (F.run z t x).1 ∈ U}

theorem open_stays (op : IsOpen U) (h : ℝ) : IsOpen (F.stays z U h) :=
  survival_open (p := fun x t => (F.run z t x).1) op
    (((F.smooth z).continuous.comp (continuous_snd.prodMk continuous_fst)).fst.continuousOn)

theorem stays_launch (ph : 0 ≤ h) : F.stays z U h ⊆ launch U := by
  intro x hx
  have a := hx 0 (left_mem_Icc.mpr ph)
  rwa [F.start] at a

theorem lost_eq (U : Set Space) (h : ℝ) :
    F.lost z U h = launch U \ F.stays z U h := by
  ext x
  simp [lost,launch,stays,and_assoc]

theorem disjoint_lost (U : Set Space) (h : ℝ) :
    Disjoint (F.lost z U h) (F.stays z U h) := by
  rw [F.lost_eq]
  exact disjoint_sdiff_left

theorem union_launch (ph : 0 ≤ h) : F.lost z U h ∪ F.stays z U h = launch U := by
  rw [F.lost_eq,sdiff_union_of_subset (F.stays_launch z ph)]

def survivors (U : Set Space) (h : ℝ) (f : PhasePoint → ℝ) :=
  ((F.stays z U h).indicator f) ∘ F.run z (-h)

theorem measurable_embedding (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ) (h : ℝ) :
    MeasurableEmbedding (F.run z h) := by
  let e : PhasePoint ≃ᵐ PhasePoint :=
    { toFun := F.run z h
      invFun := F.run z (-h)
      left_inv := F.inverse z h
      right_inv := fun y => by simpa using F.inverse z (-h) y
      measurable_toFun := (F.preserves c s z h).measurable
      measurable_invFun := (F.preserves c s z (-h)).measurable }
  exact e.measurableEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem survivor_transport (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ)
    (op : IsOpen U) {g r : PhasePoint → E}
    (ig : IntegrableOn g (F.stays z U h) phaseVolume)
    (agree : ∀ x, r (F.run z h x) = (F.stays z U h).indicator g x) :
    Integrable r phaseVolume ∧
    (∫ x, r x ∂phaseVolume) = ∫ x in F.stays z U h, g x ∂phaseVolume := by
  have mp := F.preserves c s z h
  have em := F.measurable_embedding z c s h
  have ms := (F.open_stays z op h).measurableSet
  constructor
  · apply (mp.integrable_comp_emb em).mp
    rw [show r ∘ F.run z h = (F.stays z U h).indicator g from funext agree]
    exact (integrable_indicator_iff ms).mpr ig
  · rw [← mp.integral_comp em,← integral_indicator ms]
    exact integral_congr_ae (.of_forall agree)

theorem split_transport (a : w.Outward N J) (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ)
    (ph : 0 ≤ h) {g r u : PhasePoint → E}
    (ig : IntegrableOn g (launch U) phaseVolume)
    (stay : ∀ x, r (F.run z h x) = (F.stays z U h).indicator g x)
    (exit : ∀ p ∈ F.exitPiece z U K A h, g (F.fromWall z K p) = u p) :
    Integrable r phaseVolume ∧
    IntegrableOn (fun p => exitWeight N J p • u p) (F.exitPiece z U K A h) phaseVolume ∧
    (∫ x, r x ∂phaseVolume) +
        (∫ p in F.exitPiece z U K A h, exitWeight N J p • u p ∂phaseVolume) =
          ∫ x in launch U, g x ∂phaseVolume := by
  have ie : IntegrableOn g (F.lost z U h) phaseVolume := ig.mono_set fun _ hx => hx.1
  have it := ig.mono_set (F.stays_launch z ph)
  obtain ⟨ir,er⟩ := F.survivor_transport z c s w.op it stay
  obtain ⟨iu,eu⟩ := F.exit_transport z a c s ie exit
  refine ⟨ir,iu,?_⟩
  rw [er,← eu,add_comm,← setIntegral_union (F.disjoint_lost z U h)
    (F.open_stays z w.op h).measurableSet ie it,F.union_launch z ph]

end ModalFlow
end PlasmaLean.Circular.Construction.Flow.Persist.Bath
