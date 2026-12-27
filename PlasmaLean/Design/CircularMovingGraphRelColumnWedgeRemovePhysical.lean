/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveFamily

/-! # Physical Vlasov operators on the punctured and unpunctured tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

def field (u q : ℝ) (E B : ℝ × Space → Space) (z : Domain) : Point :=
  (Average.V u z.2.2,q • (E (z.1,z.2.1) + cross (Average.V u z.2.2) (B (z.1,z.2.1))))

def diffusive (ν : ℝ → ℝ) : Angular :=
  fun f p => ν ‖p‖ * AngleTest.lap f p

def rotating (ν : ℝ → ℝ) (δ : ℝ) : Angular :=
  fun f p => AngleTest.operator f p (ν ‖p‖) δ

theorem diffusive_commutes (ν : ℝ → ℝ) : Commutes (diffusive ν) :=
  lap_commutes (fun p => ν ‖p‖)

theorem rotating_commutes (ν : ℝ → ℝ) (δ : ℝ) : Commutes (rotating ν δ) :=
  jump_commutes (fun p => ν ‖p‖) δ

theorem flight_eq (u q : ℝ) (E B : Flight.Field) (z : Domain) :
    field u q (Function.uncurry E.val) (Function.uncurry B.val) z =
      Flight.force u q E B z.1 z.2 := rfl

theorem streaming_eq (u q : Fin 6 → ℝ) (φ : Pulse.Weight)
    (U : ℝ × Space → Pulse.Transport.Values) (i : Fin 6) (z : Domain) :
    Pulse.Transport.streaming u q φ z.1 z.2.1 (U (z.1,z.2.1)) (i,z.2.2) =
    fderiv ℝ (φ i) z (1,field (u i) (q i) (fun x => readE (U x).1)
      (fun x => readB (U x).1 + (U x).2) z) := by
  unfold Pulse.Transport.streaming
  rw [Pulse.Transport.kick_eq]
  rfl

theorem lap_eq (φ : Pulse.Weight) (ν : Fin 6 → ℝ → ℝ) (i : Fin 6) (z : Domain) :
    diffusive (ν i) (sliceP (φ i) z) z.2.2 =
    ν i ‖z.2.2‖ * AngleTest.lap (fun p => Pulse.Sample.cellTest φ
      (WithLp.toLp 2 (z.1,z.2.1)) (i,p)) z.2.2 := rfl

variable {T u D : ℝ} {K : Set Space} {E B : ℝ × Space → Space}

theorem field_measurable (p : 0 < u) (q : ℝ)
    (e : Measurable E) (b : Measurable B) :
    Measurable (fun z => (field u q E B z).2) := by
  have v : Measurable (fun z : Domain => Average.V u z.2.2) :=
    ((Average.V_smooth p).continuous.comp proj.continuous).measurable
  have y : Measurable (fun z : Domain => (z.1,z.2.1)) := by fun_prop
  exact ((e.comp y).add (continuous_cross.measurable.comp (v.prodMk (b.comp y)))).const_smul q

theorem field_size (p : 0 < u) (q : ℝ) (z : Domain) :
    ‖(field u q E B z).2‖ ≤ ‖q‖ * (‖E (z.1,z.2.1)‖ + ‖B (z.1,z.2.1)‖) := by
  rw [field,norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add le_rfl ((norm_cross_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Average.V_bound p _))))) (norm_nonneg q)

theorem pulse_test {φ : Pulse.Weight} {b : ℝ} (l : 0 < b)
    (s : ∀ i, HasCompactSupport (φ i))
    (h : ∀ i z, z.2.2 ≠ 0 → ContDiffAt ℝ ∞ (φ i) z) :
    Pulse.Test (fun i => mask b (φ i)) ∧ ∀ i, ContDiff ℝ ∞ (mask b (φ i)) := by
  have m := fun i => mask_smooth l le_rfl (h i)
  exact ⟨⟨fun i => (m i).continuous,fun i => mask_compact _ (s i)⟩,m⟩

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
